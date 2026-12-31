import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FlatCollarHasItsActualNearTraceBound
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFarTracePair
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualValueTrace
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualSmoothCapPartition
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsLocalizeTheirActualTraceFunctions
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Group.Prod

noncomputable section
open MeasureTheory Set Filter Function Metric WithLp
open scoped ContDiff ENNReal NNReal Topology BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SmoothCoreHasItsActualGlobalTrace

universe u v

private abbrev X := S4StereographicMetric.E4
private abbrev Y := EuclideanSpace ℝ (Fin 3)
private abbrev Sphere := ↥(sphere (0 : X) 1)
private abbrev Chart := Fin 4 × Bool
private abbrev surf : Measure Sphere := (volume : Measure X).toSphere
private abbrev vy : Measure Y := volume
private abbrev vx : Measure X := volume
private abbrev ei : ℝ → ℝ≥0∞ := ENNReal.ofReal

private abbrev angle (x y : Sphere) : ℝ := Real.arccos (inner ℝ (x : X) (y : X))

private theorem continuous_angle : Continuous (fun q : Sphere × Sphere => angle q.1 q.2) :=
  Real.continuous_arccos.comp
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))

private abbrev gap {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Sphere → V) (q : Sphere × Sphere) : V :=
  ((angle q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)

private abbrev cutNear {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Sphere → V) (q : Sphere × Sphere) : ℝ :=
  if angle q.1 q.2 < (1 / 16 : ℝ) then ‖gap h q‖ ^ 3 else 0

private theorem gap_measurable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : Sphere → V} (hh : StronglyMeasurable h) : StronglyMeasurable (gap h) := by
  have hScalar : Measurable (fun q : Sphere × Sphere => ((angle q.1 q.2) ^ (5 / 3 : ℝ))⁻¹) :=
    ((Real.continuous_rpow_const (by norm_num : 0 ≤ (5 / 3 : ℝ))).comp continuous_angle).measurable.inv
  exact hScalar.stronglyMeasurable.smul
    ((hh.comp_measurable measurable_snd).sub (hh.comp_measurable measurable_fst))

private theorem near_measurable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : Sphere → V} (hh : StronglyMeasurable h) : Measurable (cutNear h) := by
  exact ((gap_measurable hh).norm.measurable.pow_const (3 : ℕ)).ite
    (measurableSet_lt continuous_angle.measurable measurable_const) measurable_const

private theorem near_nonneg {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Sphere → V) (q : Sphere × Sphere) : 0 ≤ cutNear h q := by
  unfold cutNear
  split <;> positivity

private theorem gap_cube {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Sphere → V) (q : Sphere × Sphere) :
    ‖gap h q‖ ^ 3 = ‖h q.2 - h q.1‖ ^ 3 / angle q.1 q.2 ^ 5 := by
  have ha : 0 ≤ angle q.1 q.2 := Real.arccos_nonneg _
  have hpow : ((angle q.1 q.2) ^ (5 / 3 : ℝ)) ^ (3 : ℕ) = angle q.1 q.2 ^ (5 : ℕ) := by
    rw [← Real.rpow_mul_natCast ha, show (5 / 3 : ℝ) * (3 : ℕ) = (5 : ℝ) by norm_num,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [gap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg ha _)),
    mul_pow, inv_pow, hpow, div_eq_mul_inv, mul_comm]

private theorem lintegral_bound_to_integral {Z : Type v} [MeasurableSpace Z]
    (μ : Measure Z) (g : Z → ℝ) (hm : Measurable g) (hg : ∀ x, 0 ≤ g x)
    (C : ℝ) (hC : 0 ≤ C) (h : (∫⁻ x, ei (g x) ∂μ) ≤ ei C) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ C := by
  have hn := ae_of_all μ hg
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2
    (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem integral_bound_to_lintegral {Z : Type v} [MeasurableSpace Z]
    {μ : Measure Z} {g : Z → ℝ} (hi : Integrable g μ) (hg : ∀ x, 0 ≤ g x)
    {C : ℝ} (h : (∫ x, g x ∂μ) ≤ C) :
    (∫⁻ x, ei (g x) ∂μ) ≤ ei C := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ hg)]
  exact ENNReal.ofReal_le_ofReal h

private abbrev flatKernel {V : Type u} [NormedAddCommGroup V] (h : Y → V)
    (q : Y × Y) : ℝ :=
  if ‖q.2‖ < 1 then ‖h (q.1 + q.2) - h q.1‖ ^ 3 / ‖q.2‖ ^ 5 else 0

private abbrev pairKernel {V : Type u} [NormedAddCommGroup V] (h : Y → V)
    (q : Y × Y) : ℝ :=
  if ‖q.2 - q.1‖ < 1 then ‖h q.2 - h q.1‖ ^ 3 / ‖q.2 - q.1‖ ^ 5 else 0

private theorem flat_kernel_measurable {V : Type u} [NormedAddCommGroup V]
    {h : Y → V} (hh : Continuous h) : Measurable (flatKernel h) := by
  exact ((((hh.comp (continuous_fst.add continuous_snd)).sub
    (hh.comp continuous_fst)).norm.pow 3).measurable.div
    ((continuous_snd.norm.pow 5).measurable)).ite
    (measurableSet_lt continuous_snd.norm.measurable measurable_const) measurable_const

private theorem flat_kernel_nonneg {V : Type u} [NormedAddCommGroup V]
    (h : Y → V) (q : Y × Y) : 0 ≤ flatKernel h q := by
  unfold flatKernel
  split <;> positivity

private theorem pair_kernel_measurable {V : Type u} [NormedAddCommGroup V]
    {h : Y → V} (hh : Continuous h) : Measurable (pairKernel h) := by
  exact ((((hh.comp continuous_snd).sub (hh.comp continuous_fst)).norm.pow 3).measurable.div
    (((continuous_snd.sub continuous_fst).norm.pow 5).measurable)).ite
    (measurableSet_lt (continuous_snd.sub continuous_fst).norm.measurable measurable_const)
    measurable_const

private theorem locally_supported_near_le {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Sphere → V) (P : Sphere → Y) (p : Y → V) (C : Set Sphere)
    (hSupport : ∀ x y : Sphere, angle x y < (1 / 16 : ℝ) →
      (h x ≠ 0 ∨ h y ≠ 0) → x ∈ C ∧ y ∈ C)
    (hRead : ∀ x ∈ C, p (P x) = h x)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, dist (P x) (P y) ≤ angle x y) (q : Sphere × Sphere) :
    ei (cutNear h q) ≤ (C ×ˢ C).indicator
      (fun q => ei (pairKernel p (P q.1,P q.2))) q := by
  by_cases hnear : angle q.1 q.2 < (1 / 16 : ℝ)
  · by_cases hz : h q.1 = 0 ∧ h q.2 = 0
    · simp only [cutNear, ite_eq_left hnear, gap, hz.1, hz.2, sub_self, smul_zero, norm_zero,
        zero_pow (by decide : (3 : ℕ) ≠ 0), ENNReal.ofReal_zero, zero_le]
    have hnz : h q.1 ≠ 0 ∨ h q.2 ≠ 0 := by
      by_cases hzero : h q.1 = 0
      · exact Or.inr fun htwo => hz ⟨hzero, htwo⟩
      · exact Or.inl hzero
    have hc := hSupport q.1 q.2 hnear hnz
    rw [indicator_of_mem (show q ∈ C ×ˢ C from hc)]
    apply ENNReal.ofReal_le_ofReal
    have hd : ‖P q.2 - P q.1‖ ≤ angle q.1 q.2 := by
      rw [← dist_eq_norm, dist_comm]
      exact hDist q.1 hc.1 q.2 hc.2
    have hs : ‖P q.2 - P q.1‖ < 1 := hd.trans_lt (hnear.trans (by norm_num))
    rw [cutNear, ite_eq_left hnear, gap_cube, pairKernel, ite_eq_left hs, hRead _ hc.1, hRead _ hc.2]
    by_cases hEq : P q.2 = P q.1
    · have h := (hRead _ hc.2).symm.trans ((congrArg p hEq).trans (hRead _ hc.1))
      rw [h, sub_self]
      norm_num
    · have hdpos : 0 < ‖P q.2 - P q.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hdpos 5)
        (pow_le_pow_left₀ hdpos.le hd 5)
  · simp only [cutNear, ite_eq_right hnear, ENNReal.ofReal_zero, zero_le]

private theorem cap_product_bound {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Sphere → V) (P : Sphere → Y) (p : Y → V)
    (C : Set Sphere) (hC : MeasurableSet C) (hp : Continuous p) (hP : Measurable P)
    (hSupport : ∀ x y : Sphere, angle x y < (1 / 16 : ℝ) →
      (h x ≠ 0 ∨ h y ≠ 0) → x ∈ C ∧ y ∈ C)
    (hRead : ∀ x ∈ C, p (P x) = h x)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, dist (P x) (P y) ≤ angle x y)
    (hMap : Measure.map P (surf.restrict C) ≤ (4 : ℝ≥0∞) • vy) :
    (∫⁻ q, ei (cutNear h q) ∂(surf.prod surf)) ≤
      16 * ∫⁻ q, ei (flatKernel p q) ∂(vy.prod vy) := by
  let k : Y × Y → ℝ≥0∞ := fun q => ei (pairKernel p q)
  have hk : Measurable k := (pair_kernel_measurable hp).ennreal_ofReal
  have hPP : Measurable (Prod.map P P) := hP.prodMap hP
  have hShear := measurePreserving_prod_sub vy vy
  have hEq : (∫⁻ q, k q ∂(vy.prod vy)) =
      ∫⁻ q, ei (flatKernel p q) ∂(vy.prod vy) := by
    calc
      _ = ∫⁻ q, ei (flatKernel p (q.1,q.2-q.1)) ∂(vy.prod vy) := by
        apply lintegral_congr
        intro q
        simp only [k, pairKernel, flatKernel, add_sub_cancel]
      _ = _ := (lintegral_map (flat_kernel_measurable hp).ennreal_ofReal hShear.measurable).symm.trans
        (by rw [hShear.map_eq])
  calc
    _ ≤ ∫⁻ q, (C ×ˢ C).indicator (k ∘ Prod.map P P) q ∂(surf.prod surf) :=
      lintegral_mono (locally_supported_near_le h P p C hSupport hRead hDist)
    _ = ∫⁻ q, k q ∂((Measure.map P (surf.restrict C)).prod
        (Measure.map P (surf.restrict C))) := by
      rw [lintegral_indicator (hC.prod hC), ← Measure.prod_restrict,
        Measure.map_prod_map _ _ hP hP, lintegral_map hk hPP]
      rfl
    _ ≤ ∫⁻ q, k q ∂(((4 : ℝ≥0∞) • vy).prod ((4 : ℝ≥0∞) • vy)) :=
      lintegral_mono' (Measure.prod_mono hMap hMap) le_rfl
    _ = _ := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure,
        lintegral_smul_measure, hEq]
      change (4 : ℝ≥0∞) * (4 * _) = 16 * _
      rw [← mul_assoc]; norm_num

private theorem sum_near_bound {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Sphere → V) (g : Chart → Sphere → V)
    (hSum : ∀ x, ∑ j, g j x = h x) (q : Sphere × Sphere) :
    cutNear h q ≤ 64 * ∑ j, cutNear (g j) q := by
  by_cases hn : angle q.1 q.2 < (1 / 16 : ℝ)
  · have he : ∑ j, gap (g j) q = gap h q := by
      simp only [gap, ← Finset.smul_sum, Finset.sum_sub_distrib, hSum]
    have hpow := pow_sum_le_card_mul_sum_pow
      (s := (Finset.univ : Finset Chart)) (f := fun j => ‖gap (g j) q‖)
      (fun _ _ => norm_nonneg _) 2
    simp only [cutNear, ite_eq_left hn, ← he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 3).trans ?_
    norm_num [Fintype.card_prod, Finset.card_univ, Fintype.card_bool] at hpow ⊢
    exact hpow
  · simp only [cutNear, ite_eq_right hn, Finset.sum_const_zero, mul_zero, le_refl]


open private splitCoordinates splitCoordinates_preserves_volume from KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume

private abbrev proj (i : Fin 4) (x : X) : Y :=
  WithLp.toLp 2 (fun j : Fin 3 => x (i.succAbove j))

private abbrev put (i : Fin 4) (t : ℝ) (z : Y) : X :=
  WithLp.toLp 2 (i.insertNth t (fun j : Fin 3 => z j))

private theorem put_coord (i : Fin 4) (t : ℝ) (z : Y) : put i t z i = t :=
  by simp only [Fin.insertNth_apply_same]

private theorem proj_put (i : Fin 4) (t : ℝ) (z : Y) : proj i (put i t z) = z := by
  ext j
  simp only [Fin.insertNth_apply_succAbove]

private theorem put_proj (i : Fin 4) (x : X) : put i (x i) (proj i x) = x := by
  ext k
  induction k using i.succAboveCases
  · exact put_coord i _ _
  · simp only [Fin.insertNth_apply_succAbove]

private def physicalCoordinates (i : Fin 4) : (Y × ℝ) ≃L[ℝ] X :=
  ({ toFun := fun q => put i q.2 q.1
     invFun := fun x => (proj i x,x i)
     left_inv := fun q => Prod.ext (proj_put ..) (put_coord ..)
     right_inv := put_proj i
     map_add' := by
       intro a b
       ext k
       induction k using i.succAboveCases <;>
         simp only [put, Prod.fst_add, Prod.snd_add, PiLp.add_apply,
           Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
     map_smul' := by
       intro a b
       ext k
       induction k using i.succAboveCases <;>
         simp only [put, PiLp.smul_apply,
           Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] <;> rfl
    } : (Y × ℝ) ≃ₗ[ℝ] X).toContinuousLinearEquiv

private theorem coord_measurable (i : Fin 4) : Measurable (fun x : X => x i) := by
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)).measurable

private theorem proj_measurable (i : Fin 4) : Measurable (proj i) := by
  exact ((physicalCoordinates i).symm.continuous.fst).measurable

private abbrev band (i : Fin 4) : Set X := {x | x i ∈ Ioo (0 : ℝ) 1}
private abbrev disc : Set Y := {z | ‖z‖ ^ 2 < 15 / 16}
private abbrev collar (i : Fin 4) : Set X :=
  {x | ‖proj i x‖ ^ 2 < 15 / 16 ∧ x i ∈ Ioo (0 : ℝ) (1 / 2)}

private theorem measurable_disc : MeasurableSet disc := by
  exact measurableSet_lt (continuous_norm.pow 2).measurable measurable_const

private theorem measurable_collar (i : Fin 4) : MeasurableSet (collar i) :=
  (proj_measurable i measurable_disc).inter (coord_measurable i measurableSet_Ioo)

private theorem collar_subset_band (i : Fin 4) : collar i ⊆ band i := by
  intro x hx
  exact ⟨hx.2.1, hx.2.2.trans (by norm_num)⟩

private theorem physical_band_lintegral (i : Fin 4) (g : X → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : Y, g (physicalCoordinates i (z,t))) =
      ∫⁻ x in band i, g x := by
  let H : ℝ × Y → ℝ≥0∞ := fun q => g (physicalCoordinates i (q.2,q.1))
  have hH : Measurable H := hg.comp (((physicalCoordinates i).continuous.measurable).comp measurable_swap)
  have eq : (splitCoordinates i) ⁻¹' ((Ioo (0 : ℝ) 1) ×ˢ (univ : Set Y)) = band i := by
    ext x
    simp only [preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    rfl
  calc
    _ = ∫⁻ q in ((Ioo (0 : ℝ) 1) ×ˢ (univ : Set Y)), H q := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hH.aemeasurable]
    _ = ∫⁻ x in (splitCoordinates i) ⁻¹' ((Ioo (0 : ℝ) 1) ×ˢ (univ : Set Y)),
        H (splitCoordinates i x) :=
      ((splitCoordinates_preserves_volume i).setLIntegral_comp_preimage_emb
        (splitCoordinates i).measurableEmbedding H (Ioo (0 : ℝ) 1 ×ˢ univ)).symm
    _ = _ := by
      rw [eq]
      apply lintegral_congr
      intro x
      change g (put i (x i) (proj i x)) = g x
      rw [put_proj]

private theorem physical_band_energy {g : X → ℝ} (i : Fin 4) (hg : Measurable g)
    (hn : ∀ x, 0 ≤ g x) {M : ℝ} (hM : 0 ≤ M)
    (hbound : (∫⁻ x in band i, ei (g x)) ≤ ei M) :
    (∫ t in Ioo (0 : ℝ) 1, ∫ z : Y, g (physicalCoordinates i (z,t))) ≤ M := by
  let H : ℝ × Y → ℝ := fun q => g (physicalCoordinates i (q.2,q.1))
  let m := ((volume : Measure ℝ).restrict (Ioo 0 1)).prod vy
  have hH : Measurable H := hg.comp (((physicalCoordinates i).continuous.measurable).comp measurable_swap)
  have hHnonneg (q : ℝ × Y) : 0 ≤ H q := hn _
  have hb : (∫⁻ q, ei (H q) ∂m) ≤ ei M := by
    rw [lintegral_prod _ hH.ennreal_ofReal.aemeasurable, physical_band_lintegral i _ hg.ennreal_ofReal]
    exact hbound
  obtain ⟨hInt, hLe⟩ := lintegral_bound_to_integral m H hH hHnonneg M hM hb
  rw [integral_prod H hInt] at hLe
  exact hLe

private theorem collar_energy_control
    (i : Fin 4) (F : X → X) (H : X → ℝ≥0∞) (C : ℝ) (hC : 0 ≤ C)
    (f energy : X → ℝ) (he : Measurable energy)
    (hF : Measurable F) (hH : Measurable H)
    (B R : Set X) (hRB : R ⊆ B)
    (hMap : Measure.map F ((vx.restrict (collar i)).withDensity H) = vx.restrict R)
    (hHlower : ∀ x ∈ collar i, ei (1 / 8) ≤ H x)
    (hzero : ∀ x ∈ band i, x ∉ collar i → f x = 0)
    (hle : ∀ x ∈ collar i, f x ≤ C * energy (F x)) :
    (∫⁻ x in band i, ei (f x)) ≤ ei (8 * C) * ∫⁻ y in B, ei (energy y) := by
  have hc := measurable_collar i
  have h8 : ei (1 / 8) * ei 8 = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  calc
    _ = ∫⁻ x in collar i, ei (f x) := by
      have hr : (vx.restrict (band i)).restrict (collar i) = vx.restrict (collar i) := by
        rw [Measure.restrict_restrict hc, inter_eq_left.mpr (collar_subset_band i)]
      rw [← hr, ← lintegral_indicator hc]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (coord_measurable i measurableSet_Ioo)] with x hx
      by_cases hcq : x ∈ collar i
      · rw [indicator_of_mem hcq]
      · rw [indicator_of_notMem hcq, hzero x hx hcq]
        exact ENNReal.ofReal_zero
    _ ≤ ∫⁻ x in collar i, H x * (ei (8 * C) * ei (energy (F x))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hc] with x hx
      calc
        _ ≤ ei C * ei (energy (F x)) := by
          rw [← ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal (hle x hx)
        _ = ei (1 / 8) * (ei (8 * C) * ei (energy (F x))) := by
          have hmul : ei (8 * C) = ei 8 * ei C := ENNReal.ofReal_mul (by norm_num)
          calc
            _ = (ei (1 / 8) * ei 8) * (ei C * ei (energy (F x))) := by rw [h8, one_mul]
            _ = _ := by rw [hmul]; ac_rfl
        _ ≤ _ := by gcongr; exact hHlower x hx
    _ = ei (8 * C) * ∫⁻ y in R, ei (energy y) := by
      have heF : Measurable (fun x => ei (energy (F x))) := he.ennreal_ofReal.comp hF
      calc
        _ = ∫⁻ x, ei (8 * C) * ei (energy (F x)) ∂((vx.restrict (collar i)).withDensity H) :=
          (lintegral_withDensity_eq_lintegral_mul _ hH
            (measurable_const.mul heF)).symm
        _ = _ := by
          rw [lintegral_const_mul _ heF, ← lintegral_map he.ennreal_ofReal hF, hMap]
    _ ≤ _ := by gcongr



theorem the_same_unit_ball_p3_smooth_core_has_its_actual_global_trace :
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let S := ↥(Metric.sphere (0 : E4) 1)
    let σ : Measure S := (volume : Measure E4).toSphere
    let B := Metric.ball (0 : E4) 1
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let B₀ := Lp V 3 σ
    let B₁ := Lp V 3 (σ.prod σ)
    let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
    let gap := fun (h : S → V) (q : S × S) =>
      ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
    ∀ (Trace : Submodule ℝ (B₀ × B₁)),
      (Trace : Set (B₀ × B₁)) =
        {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
      ∃ C : ℝ, 0 < C ∧
        ∀ (F : E4 → V), ContDiff ℝ 1 F →
          let h := fun x : S => F (x : E4)
          let near := fun q : S × S =>
            if dS q.1 q.2 < (1 / 16 : ℝ) then ‖gap h q‖ ^ 3 else 0
          let E := ∫ y in B, (‖F y‖ ^ 3 + ‖fderiv ℝ F y‖ ^ 3)
          Integrable near (σ.prod σ) ∧
          (∫ q, near q ∂(σ.prod σ)) ≤ C * E ∧
          ∃! a : Trace,
            (fun x : S => a.val.1 x) =ᵐ[σ] h ∧
            (fun q : S × S => a.val.2 q) =ᵐ[σ.prod σ] gap h ∧
            (∫ x : S, ‖a.val.1 x‖ ^ 3 ∂σ) +
              (∫ q : S × S, ‖a.val.2 q‖ ^ 3 ∂(σ.prod σ)) ≤ C * E := by
  intro V _ _ _
  dsimp only
  intro Trace hTrace
  have hFar := OriginalUnitBallP3SphereHasItsActualFarTracePair.the_same_unit_ball_p3_sphere_has_its_actual_far_trace_pair V Trace hTrace
  obtain ⟨Cf, hCf, hFar⟩ := hFar
  obtain ⟨hOpen, _, hCapRead, _, hCapDist, _⟩ := OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps.the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps
  obtain ⟨_, hW, _, hSum, _, hSmall, _⟩ := OriginalUnitBallP3SphereHasItsActualSmoothCapPartition.the_same_unit_ball_p3_sphere_has_its_actual_smooth_cap_partition
  obtain ⟨T,C,_,_,_,hC,_,hLoc⟩ := OriginalUnitBallP3SphereCapsLocalizeTheirActualTraceFunctions.the_same_unit_ball_p3_sphere_caps_localize_their_actual_trace_functions V
  let area : ℝ := ((volume : Measure Y).toSphere).real Set.univ
  let J := physicalCoordinates
  let K : Chart → ℝ := fun j =>
    9 * area * (8 * ‖J j.1 (0,1)‖ ^ 3 + ‖(J j.1).toContinuousLinearMap‖ ^ 3) * (32 * C ^ 3)
  have hK (j : Chart) : 0 ≤ K j := by
    have ha : 0 ≤ area := measureReal_nonneg
    unfold K
    positivity
  let Cnear : ℝ := 64 * ∑ j, (16 : ℝ) * K j
  have hCnear : 0 ≤ Cnear := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (hK j))
  let Cfar : ℝ := 8 * Cf / (1 / 16 : ℝ) ^ 3
  have hCfar : 0 ≤ Cfar := by unfold Cfar; positivity
  let Ctotal : ℝ := 1 + Cnear + (1 + Cfar) * 64
  refine ⟨Ctotal, by unfold Ctotal; positivity, ?_⟩
  intro F hF
  let h : Sphere → V := fun q => F (q : X)
  let energy : X → ℝ := fun y => ‖F y‖ ^ 3 + ‖fderiv ℝ F y‖ ^ 3
  let B := ball (0 : X) 1
  let E : ℝ := ∫ y in B, energy y
  change Integrable (cutNear h) (surf.prod surf) ∧
    (∫ q, cutNear h q ∂(surf.prod surf)) ≤ Ctotal * E ∧
    ∃! a : Trace,
      (fun x : Sphere => a.val.1 x) =ᵐ[surf] h ∧
      (fun q : Sphere × Sphere => a.val.2 q) =ᵐ[surf.prod surf] gap h ∧
      (∫ x : Sphere, ‖a.val.1 x‖ ^ 3 ∂surf) +
        (∫ q : Sphere × Sphere, ‖a.val.2 q‖ ^ 3 ∂(surf.prod surf)) ≤ Ctotal * E
  have hEnergy : Continuous energy :=
    (hF.continuous.norm.pow 3).add ((hF.continuous_fderiv (by norm_num)).norm.pow 3)
  have hEnergy0 (y : X) : 0 ≤ energy y := by unfold energy; positivity
  have hEnergyI : IntegrableOn energy B vx :=
    (hEnergy.continuousOn.integrableOn_compact (μ := vx) (isCompact_closedBall (0 : X) 1)).mono_set
      ball_subset_closedBall
  have hE : 0 ≤ E := integral_nonneg hEnergy0
  have hEnergyEn : (∫⁻ y in B, ei (energy y)) = ei E :=
    (ofReal_integral_eq_lintegral_ofReal hEnergyI (ae_of_all (vx.restrict B) hEnergy0)).symm
  have hh : Continuous h := hF.continuous.comp continuous_subtype_val
  let sign := fun s : Bool => if s then (1 : ℝ) else -1
  let signed := fun (j : Chart) (x : X) => sign j.2 * x j.1
  let b := fun (j : Chart) (x : X) => expNegInvGlue (signed j x - 1 / 3)
  let den := fun (x : X) => (∑ j : Chart, b j x) + (‖x‖ ^ 2 - 1) ^ 2
  let w := fun (j : Chart) (x : X) => b j x / den x
  let head := fun (s : Bool) (z : Y) => sign s * Real.sqrt (1 - ‖z‖ ^ 2)
  let phi := fun (j : Chart) (z : Y) => put j.1 (head j.2 z) z
  let forward := fun (j : Chart) (x : X) => (1 - x j.1) • phi j (proj j.1 x)
  let localized := fun (j : Chart) (x : X) =>
    (T (x j.1) * w j (phi j (proj j.1 x))) • F (forward j x)
  let g : Chart → Sphere → V := fun j q => w j (q : X) • h q
  let p : Chart → Y → V := fun j z => localized j (J j.1 (z,0))
  let cap : Chart → Set Sphere := fun j => {x | 1 / 4 < signed j (x : X)}
  obtain ⟨hLocalDiff, hLocalRead, hLocalZero, hLocalBound⟩ := hLoc F hF
  have hg (j : Chart) : Continuous (g j) :=
    (((hW j).continuous).comp continuous_subtype_val).smul hh
  have hp (j : Chart) : Continuous (p j) :=
    (hLocalDiff j).1.continuous.comp ((J j.1).continuous.comp (continuous_id.prodMk continuous_const))
  have sum_g (q : Sphere) : ∑ j, g j q = h q := by
    change (∑ j : Chart, w j (q : X) • h q) = h q
    rw [← Finset.sum_smul, hSum, one_smul]
  have hTerm (j : Chart) :
      (∫⁻ q, ei (cutNear (g j) q) ∂(surf.prod surf)) ≤ ei (16 * K j * E) := by
    let Jj := J j.1
    let loc := localized j
    let dval : X → ℝ := fun x => ‖fderiv ℝ loc x‖ ^ 3
    let vval : X → ℝ := fun x => ‖fderiv ℝ loc x (Jj (0,1))‖ ^ 3
    let density : X → ℝ≥0∞ := fun x => ei ((1 - x j.1) ^ 3 / |head j.2 (proj j.1 x)|)
    let rangeCollar : Set X :=
      {y | ‖y‖ ∈ Ioo (1 / 2 : ℝ) 1 ∧ 1 / 4 < sign j.2 * (‖y‖⁻¹ • y) j.1}
    obtain ⟨hAreaVol, hArea, hDens, hVolDens⟩ := OriginalUnitBallP3SphereCapsHaveTheirActualAreaAndVolume.the_same_unit_ball_p3_sphere_caps_have_their_actual_area_and_volume j.1 j.2
    have hPr : Measurable (proj j.1) := proj_measurable _
    have hCo : Measurable (fun z : X => z j.1) := coord_measurable _
    have hHead : Continuous (head j.2) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))
    have hPphi : Measurable (phi j) :=
      ((J j.1).continuous.measurable).comp (measurable_id.prodMk hHead.measurable)
    have hFw : Measurable (forward j) :=
      (measurable_const.sub hCo).smul (hPphi.comp hPr)
    have hdensity : Measurable density :=
      (((measurable_const.sub hCo).pow_const (3 : ℕ)).div (hHead.abs.measurable.comp hPr)).ennreal_ofReal
    have hRsubset : rangeCollar ⊆ B := by
      intro y hy
      rw [mem_ball_zero_iff]
      exact hy.1.2
    have hDc : Continuous (fderiv ℝ loc) := (hLocalDiff j).1.continuous_fderiv (by norm_num)
    have hdval : Measurable dval := (hDc.norm.pow 3).measurable
    have hvval : Measurable vval := ((hDc.clm_apply continuous_const).norm.pow 3).measurable
    have hdnonneg (x : X) : 0 ≤ dval x := by unfold dval; positivity
    have hvnonneg (x : X) : 0 ≤ vval x := by unfold vval; positivity
    have hCcube (x : X) (hx : x ∈ collar j.1) :
        dval x ≤ (4 * C ^ 3) * energy (forward j x) := by
      have H := pow_le_pow_left₀ (norm_nonneg _) (hLocalBound j x hx) (3 : ℕ)
      let a := ‖F (forward j x)‖
      let b := ‖fderiv ℝ F (forward j x)‖
      have hc : (a+b)^3 ≤ 4*(a^3+b^3) := by
        nlinarith only [mul_nonneg (add_nonneg (norm_nonneg (F (forward j x)))
          (norm_nonneg (fderiv ℝ F (forward j x)))) (sq_nonneg (a-b))]
      calc
        _ ≤ (C*(a+b))^3 := H
        _ = C^3*(a+b)^3 := mul_pow _ _ _
        _ ≤ C^3*(4*(a^3+b^3)) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by change _ = (4 * C^3)*(a^3+b^3); ring
    have hDerivEn : (∫⁻ x in band j.1, ei (dval x)) ≤ ei ((32 * C ^ 3) * E) := by
      calc
        _ ≤ ei (8 * (4 * C^3)) * ∫⁻ y in B, ei (energy y) :=
          collar_energy_control j.1 (forward j) density (4*C^3) (by positivity)
            dval energy hEnergy.measurable hFw hdensity B rangeCollar
            hRsubset hAreaVol (fun x hx => (hVolDens x hx).1)
            (fun x hx hxc => by
              have hz : fderiv ℝ loc x = 0 := hLocalZero j x hx hxc
              change ‖fderiv ℝ loc x‖ ^ 3 = 0
              rw [hz, norm_zero]
              norm_num)
            hCcube
        _ = _ := by
          rw [hEnergyEn, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (8 * (4 * C^3) : ℝ))]
          congr 1
          ring
    have hVertEn : (∫⁻ x in band j.1, ei (vval x)) ≤
        ei ((‖Jj (0,1)‖ ^ 3) * ((32 * C ^ 3) * E)) := by
      have hn : 0 ≤ ‖Jj (0,1)‖ ^ 3 := by positivity
      calc
        _ ≤ ∫⁻ x in band j.1, ei (‖Jj (0,1)‖ ^ 3) * ei (dval x) := by
          apply lintegral_mono
          intro x
          change ei (vval x) ≤ ei (‖Jj (0,1)‖ ^ 3) * ei (dval x)
          have hm : ei (‖Jj (0,1)‖ ^ 3 * dval x) = ei (‖Jj (0,1)‖ ^ 3) * ei (dval x) :=
            ENNReal.ofReal_mul hn
          rw [← hm]
          apply ENNReal.ofReal_le_ofReal
          have h := pow_le_pow_left₀ (norm_nonneg _)
            ((fderiv ℝ loc x).le_opNorm (Jj (0,1))) (3 : ℕ)
          change _ ≤ ‖Jj (0,1)‖ ^ 3 * ‖fderiv ℝ loc x‖ ^ 3
          simpa only [mul_pow, mul_comm] using h
        _ = ei (‖Jj (0,1)‖ ^ 3) * ∫⁻ x in band j.1, ei (dval x) :=
          lintegral_const_mul _ hdval.ennreal_ofReal
        _ ≤ _ := by
          have hm : ei (‖Jj (0,1)‖ ^ 3 * ((32 * C ^ 3) * E)) =
              ei (‖Jj (0,1)‖ ^ 3) * ei ((32 * C ^ 3) * E) := ENNReal.ofReal_mul hn
          rw [hm]
          gcongr
    have hDeriv := physical_band_energy j.1 hdval hdnonneg (by positivity :
      0 ≤ (32 * C ^ 3) * E) hDerivEn
    have hVert := physical_band_energy j.1 hvval hvnonneg (by positivity :
      0 ≤ (‖Jj (0,1)‖ ^ 3) * ((32 * C ^ 3) * E)) hVertEn
    obtain ⟨hFlatInt, hFlat⟩ := OriginalUnitBallP3FlatCollarHasItsActualNearTraceBound.the_same_unit_ball_p3_flat_collar_has_its_actual_near_trace_bound V Jj loc (hLocalDiff j).1 (hLocalDiff j).2
    have hFlatK : (∫ q, flatKernel (p j) q ∂(vy.prod vy)) ≤ K j * E := by
      have ha : 0 ≤ area := measureReal_nonneg
      calc
        _ ≤ 9 * area *
            (8 * (∫ t in Ioo (0 : ℝ) 1, ∫ z : Y, vval (Jj (z,t))) +
              ‖Jj.toContinuousLinearMap‖ ^ 3 *
                (∫ t in Ioo (0 : ℝ) 1, ∫ z : Y, dval (Jj (z,t)))) := hFlat
        _ ≤ 9 * area *
            (8 * ((‖Jj (0,1)‖ ^ 3) * ((32 * C ^ 3) * E)) +
              ‖Jj.toContinuousLinearMap‖ ^ 3 * ((32 * C ^ 3) * E)) := by
          gcongr
        _ = _ := by unfold K; change _ = 9 * area * (8 * ‖Jj (0,1)‖ ^ 3 +
            ‖Jj.toContinuousLinearMap‖ ^ 3) * (32 * C ^ 3) * E; ring
    have hAreaBound : Measure.map (fun q : Sphere => proj j.1 (q : X)) (surf.restrict (cap j)) ≤
        (4 : ℝ≥0∞) • vy := by
      rw [hArea]
      calc
        _ ≤ (vy.restrict disc).withDensity (fun _ => 4) := by
          apply withDensity_mono
          filter_upwards [ae_restrict_mem (μ := vy) measurable_disc] with z hz
          exact (hDens z hz).2
        _ ≤ _ := by
          rw [withDensity_const]
          gcongr
          exact Measure.restrict_le_self
    have hSupports (x y : Sphere) (hn : angle x y < (1 / 16 : ℝ))
        (hnz : g j x ≠ 0 ∨ g j y ≠ 0) : x ∈ cap j ∧ y ∈ cap j := by
      apply hSmall j x y hn
      rcases hnz with hx | hy
      · exact Or.inl (subset_tsupport _ (show w j (x : X) ≠ 0 from fun h => hx (by simp [g,h])))
      · exact Or.inr (subset_tsupport _ (show w j (y : X) ≠ 0 from fun h => hy (by simp [g,h])))
    have hRead (x : Sphere) (hx : x ∈ cap j) : p j (proj j.1 (x : X)) = g j x := by
      let z := proj j.1 (x : X)
      have hPhi : phi j z = (x : X) := (hCapRead j.1 j.2 x hx).2
      calc
        _ = localized j (put j.1 0 z) := rfl
        _ = w j (phi j (proj j.1 (put j.1 0 z))) • F (phi j (proj j.1 (put j.1 0 z))) :=
          hLocalRead j _ (put_coord j.1 _ _)
        _ = _ := by rw [proj_put, hPhi]
    have hDist (x : Sphere) (hx : x ∈ cap j) (y : Sphere) (hy : y ∈ cap j) :
        dist (proj j.1 (x : X)) (proj j.1 (y : X)) ≤ angle x y :=
      (hCapDist j.1 j.2 x y hx hy).1
    calc
      _ ≤ 16 * ∫⁻ q, ei (flatKernel (p j) q) ∂(vy.prod vy) :=
        cap_product_bound (g j) (fun q => proj j.1 (q : X)) (p j) (cap j)
          (hOpen j.1 j.2).1.measurableSet (hp j) (hPr.comp measurable_subtype_coe)
          hSupports hRead hDist hAreaBound
      _ ≤ 16 * ei (K j * E) := by
        gcongr
        exact integral_bound_to_lintegral hFlatInt (flat_kernel_nonneg (p j)) hFlatK
      _ = _ := by
        have hm : ei (16 * K j * E) = ei 16 * ei (K j * E) := by
          rw [mul_assoc]
          exact ENNReal.ofReal_mul (by norm_num)
        rw [hm]
        norm_num [ei]
  have term_integrable (j : Chart) :
      Integrable (cutNear (g j)) (surf.prod surf) ∧
        (∫ q, cutNear (g j) q ∂(surf.prod surf)) ≤ 16 * K j * E :=
    lintegral_bound_to_integral _ _ (near_measurable (hg j).stronglyMeasurable)
      (near_nonneg _) _ (by positivity) (hTerm j)
  let major := fun q => 64 * ∑ j : Chart, cutNear (g j) q
  have hMajor : Integrable major (surf.prod surf) :=
    (integrable_finsetSum Finset.univ fun j _ => (term_integrable j).1).const_mul _
  have hNearI : Integrable (cutNear h) (surf.prod surf) := by
    apply hMajor.mono' (near_measurable hh.stronglyMeasurable).aestronglyMeasurable
    exact ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (near_nonneg h q)]
      exact sum_near_bound h g sum_g q
  have hNear : (∫ q, cutNear h q ∂(surf.prod surf)) ≤ Cnear * E := by
    calc
      _ ≤ ∫ q, major q ∂(surf.prod surf) :=
        integral_mono hNearI hMajor (sum_near_bound h g sum_g)
      _ = 64 * ∑ j : Chart, ∫ q, cutNear (g j) q ∂(surf.prod surf) := by
        rw [integral_const_mul, integral_finsetSum]
        exact fun j _ => (term_integrable j).1
      _ ≤ 64 * ∑ j : Chart, 16 * K j * E :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (term_integrable j).2) (by norm_num)
      _ = _ := by unfold Cnear; rw [← Finset.sum_mul, mul_assoc]
  refine ⟨hNearI, hNear.trans (mul_le_mul_of_nonneg_right ?_ hE), ?_⟩
  · unfold Ctotal
    have : 0 ≤ (1 + Cfar) * 64 := by positivity
    linarith
  obtain ⟨_, f, ⟨hf, hfBound⟩, _⟩ := OriginalUnitBallP3SphereHasItsActualValueTrace.the_same_unit_ball_p3_sphere_has_its_actual_value_trace V F hF
  have gap_congr (a b : Sphere → V) (hab : a =ᵐ[surf] b) :
      gap a =ᵐ[surf.prod surf] gap b := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := surf) (ν := surf)).ae_eq_comp hab,
      (Measure.quasiMeasurePreserving_snd (μ := surf) (ν := surf)).ae_eq_comp hab] with q h1 h2
    change a q.1 = b q.1 at h1
    change a q.2 = b q.2 at h2
    simp only [gap, h1,h2]
  have hnEq : cutNear (fun q => f q) =ᵐ[surf.prod surf] cutNear h := by
    filter_upwards [gap_congr _ _ hf] with q H
    change (if angle q.1 q.2 < (1 / 16 : ℝ) then ‖gap (fun x => f x) q‖ ^ 3 else 0) =
      (if angle q.1 q.2 < (1 / 16 : ℝ) then ‖gap h q‖ ^ 3 else 0)
    rw [H]
  have hFnI := hNearI.congr hnEq.symm
  obtain ⟨_,_,hExists⟩ := hFar (1 / 16) (by norm_num) f
  obtain ⟨a, ⟨ha1,haBound⟩, _⟩ := hExists hFnI
  have haVal : (fun x : Sphere => a.val.1 x) =ᵐ[surf] h := by rwa [ha1]
  have traceGap (b : Trace) (hb : (fun x : Sphere => b.val.1 x) =ᵐ[surf] h) :
      (fun q : Sphere × Sphere => b.val.2 q) =ᵐ[surf.prod surf] gap h := by
    have hbmem : b.val ∈ (Trace : Set _) := b.property
    rw [hTrace] at hbmem
    exact (show (fun q : Sphere × Sphere => b.val.2 q) =ᵐ[surf.prod surf]
      gap (fun x => b.val.1 x) from hbmem).trans (gap_congr _ _ hb)
  refine ⟨a, ⟨haVal, traceGap a haVal, ?_⟩, ?_⟩
  · rw [ha1]
    have hbnd : (∫ q : Sphere × Sphere, ‖a.val.2 q‖ ^ 3 ∂(surf.prod surf)) ≤
        Cnear * E + Cfar * (∫ x : Sphere, ‖f x‖ ^ 3 ∂surf) := by
      refine haBound.trans ?_
      change (∫ q, cutNear (fun x => f x) q ∂(surf.prod surf)) + _ ≤ _
      rw [integral_congr_ae hnEq]
      exact add_le_add hNear le_rfl
    have h1Cf : 0 ≤ 1 + Cfar := by positivity
    calc
      _ ≤ (∫ x : Sphere, ‖f x‖ ^ 3 ∂surf) +
        (Cnear * E + Cfar * (∫ x : Sphere, ‖f x‖ ^ 3 ∂surf)) := add_le_add le_rfl hbnd
      _ = Cnear * E + (1+Cfar) * (∫ x : Sphere, ‖f x‖ ^ 3 ∂surf) := by ring
      _ ≤ Cnear * E + (1+Cfar) * (64 * E) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hfBound h1Cf)
      _ ≤ _ := by unfold Ctotal; nlinarith only [hE]
  · intro b hb
    apply Subtype.ext
    apply Prod.ext
    · exact Lp.ext (hb.1.trans haVal.symm)
    · exact Lp.ext (hb.2.1.trans (traceGap a haVal).symm)


#print axioms the_same_unit_ball_p3_smooth_core_has_its_actual_global_trace

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SmoothCoreHasItsActualGlobalTrace
