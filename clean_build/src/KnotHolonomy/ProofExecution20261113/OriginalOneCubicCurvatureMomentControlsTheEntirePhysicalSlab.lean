import KnotHolonomy.ProofExecution20261113.OriginalOneWeightedTemporalPrimitiveControlsEveryActualMixedRow
import KnotHolonomy.ProofExecution20261113.OriginalTheMixedQuaternionRowEstimateIntegratesOnThePhysicalSlab
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open scoped InnerProductSpace Classical
open KnotHolonomy.ProofExecution20261113
open OriginalOneWeightedTemporalPrimitiveControlsEveryActualMixedRow
open OriginalTheMixedQuaternionRowEstimateIntegratesOnThePhysicalSlab
open Filter MeasureTheory Set WithLp


namespace KnotHolonomy.ProofExecution20261113.OriginalOneCubicCurvatureMomentControlsTheEntirePhysicalSlab

universe u

private abbrev Q := Quaternion ℝ
private abbrev Row := PiLp 2 (fun _ : Fin 4 => Q)

variable {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]

private theorem slab_weight {a b : ℝ} (W : ℝ → ℝ) (hw : Continuous W)
    (V : ℝ × Y → Row) (hv : MemLp V 2 ((volume.restrict (Icc a b)).prod μ)) :
    Integrable (fun p => W p.1 * ‖V p‖ ^ 2) ((volume.restrict (Icc a b)).prod μ) := by
  obtain ⟨K, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn W (Icc a b) from hw.continuousOn)
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have ht : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod μ, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Icc)
  have hm : Measurable (fun p : ℝ × Y => W p.1) := hw.measurable.comp measurable_fst
  exact hi.bdd_mul hm.aestronglyMeasurable (c := K) (ht.mono fun p hp => hk _ hp)

private theorem split_weight {a b : ℝ} (W : ℝ → ℝ) (hw : Continuous W)
    (v : ℝ → Row) (hm : AEStronglyMeasurable v (volume.restrict (Icc a b)))
    (hi : IntegrableOn (fun t => ‖v t‖ ^ 2) (Icc a b)) :
    (∑ j : Fin 4, ∫ t in Icc a b, W t * ‖v t j‖ ^ 2) =
      ∫ t in Icc a b, W t * ‖v t‖ ^ 2 := by
  obtain ⟨K, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn W (Icc a b) from hw.continuousOn)
  have hwK : ∀ᵐ t ∂volume.restrict (Icc a b), ‖W t‖ ≤ K :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hk t ht
  have hj (j : Fin 4) : IntegrableOn (fun t => W t * ‖v t j‖ ^ 2) (Icc a b) := by
    have he : Continuous (fun z : Row => ‖z j‖ ^ 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => Q) j).norm.pow 2
    have hji : Integrable (fun t => ‖v t j‖ ^ 2) (volume.restrict (Icc a b)) := by
      refine Integrable.mono' hi (he.comp_aestronglyMeasurable hm) ?_
      filter_upwards with t
      change ‖‖v t j‖ ^ 2‖ ≤ ‖v t‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun k : Fin 4 => ‖v t k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact hji.bdd_mul hw.aestronglyMeasurable hwK
  rw [← integral_finsetSum _ (fun j _ => hj j)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change (∑ j : Fin 4, W t * ‖v t j‖ ^ 2) = W t * ‖v t‖ ^ 2
  rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2 _ (v t)]

private theorem weighted_slices {a b : ℝ} (W : ℝ → ℝ) (hw : Continuous W)
    (V : ℝ × Y → Row) (hv : MemLp V 2 ((volume.restrict (Icc a b)).prod μ)) :
    ∀ᵐ x ∂μ, (∑ j : Fin 4, ∫ t in Icc a b, W t * ‖V (t, x) j‖ ^ 2) =
      ∫ t in Icc a b, W t * ‖V (t, x)‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  filter_upwards [hv.aestronglyMeasurable.prodMk_right, hi.prod_left_ae] with x hm hx
  exact split_weight W hw (fun t => V (t, x)) hm hx

private theorem sum_components (a b : ℝ) (W : ℝ → ℝ) (ha : W a = 1)
    (R C : ℝ → Row)
    (hR : (∑ j : Fin 4, ∫ t in Icc a b, W t * ‖R t j‖ ^ 2) =
      ∫ t in Icc a b, W t * ‖R t‖ ^ 2)
    (hC : (∑ j : Fin 4, ∫ t in Icc a b, (W t) ^ 3 * ‖C t j‖ ^ 2) =
      ∫ t in Icc a b, (W t) ^ 3 * ‖C t‖ ^ 2)
    (h : ∀ j : Fin 4,
      (∫ t in Icc a b, W t * ‖R t j‖ ^ 2) + (W a) ^ 2 * ‖R a j‖ ^ 2 ≤
        (W b) ^ 2 * ‖R b j‖ ^ 2 + ∫ t in Icc a b, (W t) ^ 3 * ‖C t j‖ ^ 2) :
    (∫ t in Icc a b, W t * ‖R t‖ ^ 2) + ‖R a‖ ^ 2 ≤
      (W b) ^ 2 * ‖R b‖ ^ 2 + ∫ t in Icc a b, (W t) ^ 3 * ‖C t‖ ^ 2 := by
  have hs :
      (∑ j : Fin 4, ((∫ t in Icc a b, W t * ‖R t j‖ ^ 2) + (W a) ^ 2 * ‖R a j‖ ^ 2)) ≤
        ∑ j : Fin 4, ((W b) ^ 2 * ‖R b j‖ ^ 2 +
          ∫ t in Icc a b, (W t) ^ 3 * ‖C t j‖ ^ 2) :=
    Finset.sum_le_sum fun j _ => h j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hR, hC, ← Finset.mul_sum,
    ← Finset.mul_sum, ha, one_pow, one_mul] at hs
  rw [PiLp.norm_sq_eq_of_L2 _ (R a), PiLp.norm_sq_eq_of_L2 _ (R b)]
  exact hs

private theorem integrate_lines {τ : Measure ℝ} [SFinite τ]
    (L H : ℝ × Y → ℝ) (A B : Y → ℝ) (k : ℝ)
    (hl : Integrable L (τ.prod μ)) (hh : Integrable H (τ.prod μ))
    (ha : Integrable A μ) (hb : Integrable B μ)
    (h : ∀ᵐ x ∂μ, (∫ t, L (t, x) ∂τ) + A x ≤ k * B x + ∫ t, H (t, x) ∂τ) :
    (∫ p, L p ∂τ.prod μ) + (∫ x, A x ∂μ) ≤
      k * (∫ x, B x ∂μ) + ∫ p, H p ∂τ.prod μ := by
  rw [integral_prod_symm L hl, integral_prod_symm H hh, ← integral_const_mul,
    ← integral_add hl.integral_prod_right ha,
    ← integral_add (hb.const_mul k) hh.integral_prod_right]
  exact integral_mono_ae (hl.integral_prod_right.add ha)
    ((hb.const_mul k).add hh.integral_prod_right) h

theorem one_cubic_curvature_moment_controls_the_entire_physical_slab :
  ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U →
    (∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) x) →
    (∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) x) →
    (∀ x ∈ U, ContDiffAt ℝ 2 w x) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
    let r := fun j y => d j w y + B j y * w y - w y * A j y
    let _a' := fun j y => -(r j y * star (w y))
    (∀ y ∈ U, ‖w y‖ = 1) →
    (∀ y ∈ U, B 0 y = 0) →
    (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) →
    (∀ y ∈ U, r 0 y = 0) →
    let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (x : EuclideanSpace ℝ (Fin 4)) i j =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
    ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
      (y : Y → EuclideanSpace ℝ (Fin 4)), Measurable y →
    ∀ a b : ℝ, a < b →
    let ν := (volume.restrict (Icc a b)).prod μ
    let ℓ := fun p : ℝ × Y => y p.2 + p.1 • e 0
    (∀ᵐ x ∂μ, ∀ t ∈ Icc a b, ℓ (t, x) ∈ U) →
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let R := fun p => (WithLp.toLp 2 (fun j => r j (ℓ p)) : V)
    let C := fun p => (WithLp.toLp 2 (fun j => F A (ℓ p) 0 j) : V)
    MemLp (fun x => R (b, x)) 2 μ → MemLp C 2 ν →
    let W := fun t : ℝ => 1 + t - a
    MemLp R 2 ν ∧
    Integrable (fun p => W p.1 * ‖R p‖ ^ 2) ν ∧
    Integrable (fun p => (W p.1) ^ 3 * ‖C p‖ ^ 2) ν ∧
    (∫ p, W p.1 * ‖R p‖ ^ 2 ∂ν) + (∫ x, ‖R (a, x)‖ ^ 2 ∂μ) ≤
      (W b) ^ 2 * (∫ x, ‖R (b, x)‖ ^ 2 ∂μ) +
        ∫ p, (W p.1) ^ 3 * ‖C p‖ ^ 2 ∂ν := by
  intro A B w U hU hA hB hw e d r _a' hn hb hc hr F Y mY μ sμ y hy
    a b hab ν ℓ hℓ V R C h₀ hC W
  have hp := the_mixed_quaternion_row_estimate_integrates_on_the_physical_slab
    A B w U hU hA hB hw hn hb hc hr Y μ y hy a b hab b ⟨hab.le, le_rfl⟩ hℓ h₀ hC
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hleft : MemLp (fun x => R (a, x)) 2 μ := (hp.1 a ha).1
  have hR : MemLp R 2 ν := hp.2.1
  have hw₁ : Continuous W := (continuous_const.add continuous_id).sub continuous_const
  have hw₃ : Continuous (fun t => (W t) ^ 3) := hw₁.pow 3
  have hl := slab_weight (a := a) (b := b) (μ := μ) W hw₁ R hR
  have hh := slab_weight (a := a) (b := b) (μ := μ) (fun t => (W t) ^ 3) hw₃ C hC
  refine ⟨hR, hl, hh, ?_⟩
  refine integrate_lines (τ := volume.restrict (Icc a b)) (μ := μ)
    (fun p => W p.1 * ‖R p‖ ^ 2) (fun p => (W p.1) ^ 3 * ‖C p‖ ^ 2)
    (fun x => ‖R (a, x)‖ ^ 2) (fun x => ‖R (b, x)‖ ^ 2) ((W b) ^ 2)
    hl hh ((memLp_two_iff_integrable_sq_norm hleft.aestronglyMeasurable).mp hleft)
    ((memLp_two_iff_integrable_sq_norm h₀.aestronglyMeasurable).mp h₀) ?_
  have hsR := weighted_slices (a := a) (b := b) (μ := μ) W hw₁ R hR
  have hsC := weighted_slices (a := a) (b := b) (μ := μ) (fun t => (W t) ^ 3) hw₃ C hC
  filter_upwards [hℓ, hsR, hsC] with x hx hxR hxC
  have hWa : W a = 1 := by
    change 1 + a - a = 1
    ring
  refine sum_components a b W hWa (fun t => R (t, x)) (fun t => C (t, x)) hxR hxC ?_
  intro j
  exact one_weighted_temporal_primitive_controls_every_actual_mixed_row
    A B w U hU hA hB hw hn hb hc hr (y x) a b hab hx j a ha

private theorem checkedExpected :
  ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U →
    (∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) x) →
    (∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) x) →
    (∀ x ∈ U, ContDiffAt ℝ 2 w x) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
    let r := fun j y => d j w y + B j y * w y - w y * A j y
    let _a' := fun j y => -(r j y * star (w y))
    (∀ y ∈ U, ‖w y‖ = 1) →
    (∀ y ∈ U, B 0 y = 0) →
    (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) →
    (∀ y ∈ U, r 0 y = 0) →
    let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (x : EuclideanSpace ℝ (Fin 4)) i j =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
    ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
      (y : Y → EuclideanSpace ℝ (Fin 4)), Measurable y →
    ∀ a b : ℝ, a < b →
    let ν := (volume.restrict (Icc a b)).prod μ
    let ℓ := fun p : ℝ × Y => y p.2 + p.1 • e 0
    (∀ᵐ x ∂μ, ∀ t ∈ Icc a b, ℓ (t, x) ∈ U) →
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let R := fun p => (WithLp.toLp 2 (fun j => r j (ℓ p)) : V)
    let C := fun p => (WithLp.toLp 2 (fun j => F A (ℓ p) 0 j) : V)
    MemLp (fun x => R (b, x)) 2 μ → MemLp C 2 ν →
    let W := fun t : ℝ => 1 + t - a
    MemLp R 2 ν ∧
    Integrable (fun p => W p.1 * ‖R p‖ ^ 2) ν ∧
    Integrable (fun p => (W p.1) ^ 3 * ‖C p‖ ^ 2) ν ∧
    (∫ p, W p.1 * ‖R p‖ ^ 2 ∂ν) + (∫ x, ‖R (a, x)‖ ^ 2 ∂μ) ≤
      (W b) ^ 2 * (∫ x, ‖R (b, x)‖ ^ 2 ∂μ) +
        ∫ p, (W p.1) ^ 3 * ‖C p‖ ^ 2 ∂ν := one_cubic_curvature_moment_controls_the_entire_physical_slab.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCubicCurvatureMomentControlsTheEntirePhysicalSlab
