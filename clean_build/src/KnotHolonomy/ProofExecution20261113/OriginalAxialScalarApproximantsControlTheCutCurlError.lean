import KnotHolonomy.ProofExecution20261113.OriginalClosedScalarGraphHasItsActualEndSquareIntegral
import KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells (Axial)
open private product_of_slices common_rows from
  KnotHolonomy.ProofExecution20261113.OriginalClosedScalarGraphHasItsActualEndSquareIntegral
open private bounded_multiplier derivative_bound from
  KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxialScalarApproximantsControlTheCutCurlError

private abbrev Triple := EuclideanSpace ℝ (Fin 3)

section Product

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y}

/-- On the product we first replace both almost strongly measurable
functions by measurable versions. Only the equality set of the versions
is used in the reverse direction of the product a.e. theorem. -/
private theorem joint_equality [SFinite μ] (d : ℕ)
    (f g : ℝ × Y → EuclideanSpace ℝ (Fin d))
    (hf : AEStronglyMeasurable f (Axial.prod μ))
    (hg : AEStronglyMeasurable g (Axial.prod μ))
    (h : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, f (t,q) = g (t,q)) :
    f =ᵐ[Axial.prod μ] g := by
  refine hf.ae_eq_mk.trans (EventuallyEq.trans ?_ hg.ae_eq_mk.symm)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2
  filter_upwards [h, Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
    Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with t ht hft hgt
  filter_upwards [ht, hft, hgt] with q hq hfq hgq
  exact hfq.symm.trans (hq.trans hgq)

private def readThree (P : Fin 3 → Lp ℝ 2 (Axial.prod μ)) (x : ℝ × Y) : Triple :=
  WithLp.toLp 2 (fun i => P i x)

-- The joint representative is defined before comparing any slices.
private theorem read_measurable (P : Fin 3 → Lp ℝ 2 (Axial.prod μ)) :
    StronglyMeasurable (readThree P) := by
  have hm : Measurable (fun x => fun i : Fin 3 => P i x) :=
    Measurable.of_eval fun i => (Lp.stronglyMeasurable (P i)).measurable
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp hm).stronglyMeasurable

private theorem read_memLp (P : Fin 3 → Lp ℝ 2 (Axial.prod μ)) :
    MemLp (readThree P) 2 (Axial.prod μ) := by
  apply (memLp_two_iff_integrable_sq_norm (read_measurable P).aestronglyMeasurable).mpr
  have hi : Integrable (fun x => ∑ i : Fin 3, ‖P i x‖ ^ 2) (Axial.prod μ) :=
    integrable_finsetSum (f := fun i x => ‖P i x‖ ^ 2) Finset.univ
      (fun i _ => (Lp.memLp (P i)).norm.integrable_sq)
  refine hi.congr (Eventually.of_forall fun x => ?_)
  exact (EuclideanSpace.norm_sq_eq (readThree P x)).symm

private theorem read_rows (P : Fin 3 → Lp ℝ 2 (Axial.prod μ))
    (R : Fin 3 → Lp (Lp ℝ 2 μ) 2 Axial)
    (h : ∀ i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, R i t q = P i (t,q)) :
    ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, readThree P (t,q) i = R i t q := by
  filter_upwards [common_rows R (fun z i => P i z) h] with t ht
  filter_upwards [ht] with q hq
  exact fun i => (hq i).symm

-- Subtraction in the outer L² space and subtraction in the inner
-- L² space each introduce their own almost-everywhere equality.
private theorem subtract_rows
    (R L : Fin 3 → Lp (Lp ℝ 2 μ) 2 Axial)
    (U A : ℝ × Y → Triple)
    (hu : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, U (t,q) i = R i t q)
    (ha : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, A (t,q) i = L i t q) :
    ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3,
      (R i - L i) t q = (U (t,q) - A (t,q)) i := by
  have ho : ∀ᵐ t ∂Axial, ∀ i, (R i - L i) t = R i t - L i t :=
    ae_all_iff.mpr fun i => Lp.coeFn_sub _ _
  filter_upwards [ho, hu, ha] with t ht hut hat
  have hi : ∀ᵐ q ∂μ, ∀ i, (R i t - L i t) q = R i t q - L i t q :=
    ae_all_iff.mpr fun i => Lp.coeFn_sub _ _
  filter_upwards [hi, hut, hat] with q hq huq haq
  intro i
  rw [ht i, hq i, ← huq i, ← haq i]
  rfl

private theorem square_of_difference [SFinite μ]
    (R L : Fin 3 → Lp (Lp ℝ 2 μ) 2 Axial)
    (U A : ℝ × Y → Triple)
    (hU : MemLp U 2 (Axial.prod μ)) (hA : MemLp A 2 (Axial.prod μ))
    (hu : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, U (t,q) i = R i t q)
    (ha : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, A (t,q) i = L i t q) :
    (∫ x, ‖U x - A x‖ ^ 2 ∂(Axial.prod μ)) = ∑ i : Fin 3, ‖R i - L i‖ ^ 2 := by
  have hi : Integrable (fun x => 2 * ‖U x - A x‖ ^ 2) (Axial.prod μ) :=
    (hU.sub hA).norm.integrable_sq.const_mul 2
  have he : (∫ x, 2 * ‖U x - A x‖ ^ 2 ∂(Axial.prod μ)) =
      2 * ∑ i : Fin 3, ‖R i - L i‖ ^ 2 := by
    refine product_of_slices (fun i => R i - L i) _ hi ?_
    filter_upwards [subtract_rows R L U A hu ha] with t ht
    filter_upwards [ht] with q hq
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [hq]
  rw [integral_const_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he

private theorem slice_limit
    (L : Fin 3 → Lp (Lp ℝ 2 μ) 2 Axial)
    (Ln : ℕ → Fin 3 → Lp (Lp ℝ 2 μ) 2 Axial)
    (h : ∀ i, Tendsto (fun n => Ln n i) atTop (𝓝 (L i))) :
    Tendsto (fun n => ∑ i : Fin 3, ‖Ln n i - L i‖ ^ 2) atTop (𝓝 0) := by
  have hh (i : Fin 3) : Tendsto (fun n => ‖Ln n i - L i‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((h i).sub (tendsto_const_nhds (x := L i))).norm.pow 2
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun i _ => hh i)

end Product

section Error

variable {Y : Type} [MeasurableSpace Y] {ν : Measure (ℝ × Y)}

private theorem difference_bound (a c u : Triple) :
    ‖a - c‖ ^ 2 ≤ 2 * (‖a - u‖ ^ 2 + ‖c - u‖ ^ 2) := by
  have h : ‖a - c‖ ≤ ‖a - u‖ + ‖c - u‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a - u) (c - u)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hsq, sq_nonneg (‖a - u‖ - ‖c - u‖)]

private theorem weighted_bound (a c u : Triple) (s D : ℝ) (hs : ‖s‖ ≤ D) :
    ‖s • (a - c)‖ ^ 2 ≤ (D ^ 2 * 2) * (‖a - u‖ ^ 2 + ‖c - u‖ ^ 2) := by
  rw [norm_smul, mul_pow, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs 2)
    (difference_bound a c u) (sq_nonneg _) (sq_nonneg _)

private theorem weighted_integral_bound
    (a c u : ℝ × Y → Triple) (s : ℝ → ℝ) (D : ℝ) (hs : ∀ t, ‖s t‖ ≤ D)
    (ha : MemLp a 2 ν) (hc : MemLp c 2 ν) (hu : MemLp u 2 ν)
    (hm : MemLp (fun x => s x.1 • (a x - c x)) 2 ν) :
    (∫ x, ‖s x.1 • (a x - c x)‖ ^ 2 ∂ν) ≤
      (D ^ 2 * 2) * ((∫ x, ‖a x - u x‖ ^ 2 ∂ν) + (∫ x, ‖c x - u x‖ ^ 2 ∂ν)) := by
  have ia : Integrable (fun x => ‖a x - u x‖ ^ 2) ν := (ha.sub hu).norm.integrable_sq
  have ic : Integrable (fun x => ‖c x - u x‖ ^ 2) ν := (hc.sub hu).norm.integrable_sq
  rw [← integral_add ia ic, ← integral_const_mul]
  apply integral_mono_ae hm.norm.integrable_sq ((ia.add ic).const_mul _)
  exact Eventually.of_forall fun x => weighted_bound (a x) (c x) (u x) _ D (hs x.1)

private theorem weighted_limit
    (a c : ℕ → ℝ × Y → Triple) (u : ℝ × Y → Triple)
    (s : ℝ → ℝ) (D : ℝ) (hs : ∀ t, ‖s t‖ ≤ D)
    (ha : ∀ n, MemLp (a n) 2 ν) (hc : ∀ n, MemLp (c n) 2 ν)
    (hu : MemLp u 2 ν) (hm : ∀ n, MemLp (fun x => s x.1 • (a n x - c n x)) 2 ν)
    (ha₀ : Tendsto (fun n => ∫ x, ‖a n x - u x‖ ^ 2 ∂ν) atTop (𝓝 0))
    (hc₀ : Tendsto (fun n => ∫ x, ‖c n x - u x‖ ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖s x.1 • (a n x - c n x)‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  have h := (ha₀.add hc₀).const_mul (D ^ 2 * 2)
  rw [zero_add, mul_zero] at h
  exact squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _)
    (fun n => weighted_integral_bound (a n) (c n) u s D hs (ha n) (hc n) hu (hm n)) h

private theorem scaled_limit
    (E : ℕ → ℝ × Y → Triple)
    (hm : ∀ n, MemLp (E n) 2 ν)
    (ht : Tendsto (fun n => ∫ x, ‖E n x‖ ^ 2 ∂ν) atTop (𝓝 0)) (H : ℝ) :
    (∀ n, Integrable (fun x => H * ‖E n x‖ ^ 2) ν) ∧
    Tendsto (fun n => ∫ x, H * ‖E n x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  refine ⟨fun n => (hm n).norm.integrable_sq.const_mul H, ?_⟩
  simp only [integral_const_mul]
  simpa only [mul_zero] using ht.const_mul H

omit [MeasurableSpace Y] in
private theorem error_support (s : ℝ → ℝ)
    (hl : ∀ t ≤ (5 : ℝ) / 4, s t = 0) (hr : ∀ t ≥ (7 : ℝ) / 4, s t = 0)
    (a c : ℝ × Y → Triple) (x : ℝ × Y)
    (hx : x.1 ∉ Ioo ((5 : ℝ) / 4) (7 / 4)) :
    s x.1 • (a x - c x) = 0 := by
  by_cases h : x.1 ≤ (5 : ℝ) / 4
  · rw [hl _ h, zero_smul]
  have h' : (7 : ℝ) / 4 ≤ x.1 := le_of_not_gt fun h' => hx ⟨lt_of_not_ge h, h'⟩
  rw [hr _ h', zero_smul]

end Error

/-- The approximating three-vector is read directly from the joint
scalar classes. The derivative term uses an independently supplied
curl approximation to the same limit. -/
theorem axial_scalar_approximants_control_the_cut_curl_error :
    ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ],
    let V := EuclideanSpace ℝ (Fin 3)
    let ρ := Axial.prod μ
    let Slice := Lp (Lp ℝ 2 μ) 2 Axial
    ∀ (L : Fin 3 → Slice) (Ln : ℕ → Fin 3 → Slice) (Pn : ℕ → Fin 3 → Lp ℝ 2 ρ),
    (∀ i, Tendsto (fun n => Ln n i) atTop (𝓝 (L i))) →
    (∀ n i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, Ln n i t q = Pn n i (t,q)) →
    ∀ A : ℝ × Y → V, MemLp A 2 ρ →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, A (t,q) i = L i t q) →
    ∀ Cn : ℕ → ℝ × Y → V, (∀ n, MemLp (Cn n) 2 ρ) →
    Tendsto (fun n => ∫ x, ‖Cn n x - A x‖ ^ 2 ∂ρ) atTop (𝓝 0) →
    ∀ χ' : ℝ → ℝ, Continuous χ' →
    (∀ t ≤ (5 : ℝ) / 4, χ' t = 0) → (∀ t ≥ (7 : ℝ) / 4, χ' t = 0) →
    let An := fun n (x : ℝ × Y) => (WithLp.toLp 2 (fun i => Pn n i x) : V)
    let E := fun n (x : ℝ × Y) => χ' x.1 • (An n x - Cn n x)
    (∀ n, StronglyMeasurable (An n) ∧ MemLp (An n) 2 ρ) ∧
    (∀ n, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, An n (t,q) i = Ln n i t q) ∧
    (∀ n, (∫ x, ‖An n x - A x‖ ^ 2 ∂ρ) = ∑ i : Fin 3, ‖Ln n i - L i‖ ^ 2) ∧
    Tendsto (fun n => ∫ x, ‖An n x - A x‖ ^ 2 ∂ρ) atTop (𝓝 0) ∧
    (∀ n, MemLp (E n) 2 ρ) ∧
    (∀ n (x : ℝ × Y), x.1 ∉ Ioo ((5 : ℝ) / 4) (7 / 4) → E n x = 0) ∧
    Tendsto (fun n => ∫ x, ‖E n x‖ ^ 2 ∂ρ) atTop (𝓝 0) ∧
    (∀ H : ℝ, 0 ≤ H →
      (∀ n, Integrable (fun x => H * ‖E n x‖ ^ 2) ρ) ∧
      Tendsto (fun n => ∫ x, H * ‖E n x‖ ^ 2 ∂ρ) atTop (𝓝 0)) ∧
    (∀ (d : ℕ) (f g : ℝ × Y → EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable f ρ → AEStronglyMeasurable g ρ →
      (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, f (t,q) = g (t,q)) → f =ᵐ[ρ] g) := by
  intro Y _ μ _ V ρ Slice L Ln Pn hL hP A hA ha Cn hC hc χ' hd hl hr An E
  have hm (n : ℕ) : MemLp (An n) 2 ρ := read_memLp (Pn n)
  have hrow (n : ℕ) : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, An n (t,q) i = Ln n i t q :=
    read_rows (Pn n) (Ln n) (hP n)
  have heq (n : ℕ) : (∫ x, ‖An n x - A x‖ ^ 2 ∂ρ) = ∑ i : Fin 3, ‖Ln n i - L i‖ ^ 2 :=
    square_of_difference (Ln n) L (An n) A (hm n) hA (hrow n) ha
  have hlim : Tendsto (fun n => ∫ x, ‖An n x - A x‖ ^ 2 ∂ρ) atTop (𝓝 0) := by
    simp only [heq]
    exact slice_limit L Ln hL
  obtain ⟨D, hD⟩ := derivative_bound 1 (5 / 4) (7 / 4) hd hl hr
  have hχ : ∀ t, ‖χ' t‖ ≤ D := by simpa only [one_mul] using hD
  have hem (n : ℕ) : MemLp (E n) 2 ρ :=
    bounded_multiplier ((hm n).sub (hC n)) hd hχ
  have helim : Tendsto (fun n => ∫ x, ‖E n x‖ ^ 2 ∂ρ) atTop (𝓝 0) :=
    weighted_limit An Cn A χ' D hχ hm hC hA hem hlim hc
  exact ⟨fun n => ⟨read_measurable (Pn n), hm n⟩, hrow, heq, hlim, hem,
    fun n => error_support χ' hl hr (An n) (Cn n), helim, (fun H _ => scaled_limit E hem helim H),
    joint_equality (μ := μ)⟩

private theorem checkedExpected :
  ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ],
    let V := EuclideanSpace ℝ (Fin 3)
    let ρ := Axial.prod μ
    let Slice := Lp (Lp ℝ 2 μ) 2 Axial
    ∀ (L : Fin 3 → Slice) (Ln : ℕ → Fin 3 → Slice) (Pn : ℕ → Fin 3 → Lp ℝ 2 ρ),
    (∀ i, Tendsto (fun n => Ln n i) atTop (𝓝 (L i))) →
    (∀ n i, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, Ln n i t q = Pn n i (t,q)) →
    ∀ A : ℝ × Y → V, MemLp A 2 ρ →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, A (t,q) i = L i t q) →
    ∀ Cn : ℕ → ℝ × Y → V, (∀ n, MemLp (Cn n) 2 ρ) →
    Tendsto (fun n => ∫ x, ‖Cn n x - A x‖ ^ 2 ∂ρ) atTop (𝓝 0) →
    ∀ χ' : ℝ → ℝ, Continuous χ' →
    (∀ t ≤ (5 : ℝ) / 4, χ' t = 0) → (∀ t ≥ (7 : ℝ) / 4, χ' t = 0) →
    let An := fun n (x : ℝ × Y) => (WithLp.toLp 2 (fun i => Pn n i x) : V)
    let E := fun n (x : ℝ × Y) => χ' x.1 • (An n x - Cn n x)
    (∀ n, StronglyMeasurable (An n) ∧ MemLp (An n) 2 ρ) ∧
    (∀ n, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, ∀ i : Fin 3, An n (t,q) i = Ln n i t q) ∧
    (∀ n, (∫ x, ‖An n x - A x‖ ^ 2 ∂ρ) = ∑ i : Fin 3, ‖Ln n i - L i‖ ^ 2) ∧
    Tendsto (fun n => ∫ x, ‖An n x - A x‖ ^ 2 ∂ρ) atTop (𝓝 0) ∧
    (∀ n, MemLp (E n) 2 ρ) ∧
    (∀ n (x : ℝ × Y), x.1 ∉ Ioo ((5 : ℝ) / 4) (7 / 4) → E n x = 0) ∧
    Tendsto (fun n => ∫ x, ‖E n x‖ ^ 2 ∂ρ) atTop (𝓝 0) ∧
    (∀ H : ℝ, 0 ≤ H →
      (∀ n, Integrable (fun x => H * ‖E n x‖ ^ 2) ρ) ∧
      Tendsto (fun n => ∫ x, H * ‖E n x‖ ^ 2 ∂ρ) atTop (𝓝 0)) ∧
    (∀ (d : ℕ) (f g : ℝ × Y → EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable f ρ → AEStronglyMeasurable g ρ →
      (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, f (t,q) = g (t,q)) → f =ᵐ[ρ] g) := axial_scalar_approximants_control_the_cut_curl_error

end KnotHolonomy.ProofExecution20261113.OriginalAxialScalarApproximantsControlTheCutCurlError
