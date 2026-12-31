import KnotHolonomy.ProofExecution20261113.OriginalOneWeightedTemporalPrimitiveControlsEveryActualMixedRow
import KnotHolonomy.ProofExecution20261113.OriginalOneCubicCurvatureMomentControlsTheEntirePhysicalSlab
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
open OriginalOneCubicCurvatureMomentControlsTheEntirePhysicalSlab
open Filter MeasureTheory Set WithLp


namespace KnotHolonomy.ProofExecution20261113.OriginalTheCubicCurvatureMomentUsesTheActualFrameAtEachBasePoint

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

private abbrev X := EuclideanSpace ℝ (Fin 4)

private theorem residual_continuous
    (A B : Fin 4 → X → Q) (w : X → Q) (e : Fin 4 → X)
    (U : Set X)
    (hA : ∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) x)
    (hB : ∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) x)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w x) :
    ContinuousOn (fun z => (toLp 2 (fun j =>
      fderiv ℝ w z (e j) + B j z * w z - w z * A j z) : Row)) U := by
  let r := fun j z => fderiv ℝ w z (e j) + B j z * w z - w z * A j z
  have hc (j : Fin 4) : ContinuousOn (r j) U := by
    intro x hx
    have hd : ContinuousAt (fun z => fderiv ℝ w z (e j)) x :=
      ((hw x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    have h := (hw x hx).continuousAt
    exact ((hd.add ((hB x hx j).continuousAt.mul h)).sub
      (h.mul (hA x hx j).continuousAt)).continuousWithinAt
  have hp : ContinuousOn (fun z j => r j z) U := continuousOn_pi.mpr hc
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => Q)).comp_continuousOn hp

-- Equalities on the closed line suffice for both traces and both set integrals.
private theorem transport_component {a b : ℝ} (hab : a < b) (W : ℝ → ℝ)
    (u v r c : ℝ → Q)
    (he : ∀ t ∈ Icc a b, u t = r t ∧ v t = c t)
    (h : (∫ t in Icc a b, W t * ‖r t‖ ^ 2) + (W a) ^ 2 * ‖r a‖ ^ 2 ≤
      (W b) ^ 2 * ‖r b‖ ^ 2 + ∫ t in Icc a b, (W t) ^ 3 * ‖c t‖ ^ 2) :
    (∫ t in Icc a b, W t * ‖u t‖ ^ 2) + (W a) ^ 2 * ‖u a‖ ^ 2 ≤
      (W b) ^ 2 * ‖u b‖ ^ 2 + ∫ t in Icc a b, (W t) ^ 3 * ‖v t‖ ^ 2 := by
  have hu : (∫ t in Icc a b, W t * ‖u t‖ ^ 2) =
      ∫ t in Icc a b, W t * ‖r t‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact congrArg (fun q : Q => W t * ‖q‖ ^ 2) (he t ht).1
  have hv : (∫ t in Icc a b, (W t) ^ 3 * ‖v t‖ ^ 2) =
      ∫ t in Icc a b, (W t) ^ 3 * ‖c t‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact congrArg (fun q : Q => (W t) ^ 3 * ‖q‖ ^ 2) (he t ht).2
  rw [hu, hv, (he a ⟨le_rfl, hab.le⟩).1, (he b ⟨hab.le, le_rfl⟩).1]
  exact h

-- Only time-line integrability is used here. The global weighted norm is
-- obtained from the spatial integral of the majorant.
private theorem integrable_from_lines {a b : ℝ}
    (L : ℝ × Y → ℝ) (g : Y → ℝ)
    (hm : AEStronglyMeasurable L ((volume.restrict (Icc a b)).prod μ))
    (hg : Integrable g μ)
    (hp : ∀ x t, t ∈ Icc a b → 0 ≤ L (t, x))
    (hi : ∀ᵐ x ∂μ, IntegrableOn (fun t => L (t, x)) (Icc a b))
    (hle : ∀ᵐ x ∂μ, (∫ t in Icc a b, L (t, x)) ≤ g x) :
    Integrable L ((volume.restrict (Icc a b)).prod μ) := by
  refine (integrable_prod_iff' hm).mpr ⟨hi, ?_⟩
  have hm' : AEStronglyMeasurable (fun x => ∫ t in Icc a b, ‖L (t, x)‖) μ :=
    hm.norm.prod_swap.integral_prod_right'
  refine Integrable.mono' hg hm' ?_
  filter_upwards [hle] with x hx
  change ‖∫ t in Icc a b, ‖L (t, x)‖‖ ≤ g x
  have hn : 0 ≤ ∫ t in Icc a b, ‖L (t, x)‖ :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.norm_of_nonneg hn]
  refine le_trans (le_of_eq ?_) hx
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact Real.norm_of_nonneg (hp x t ht)

private theorem remove_weight {a b : ℝ} (W : ℝ → ℝ) (R : ℝ × Y → Row)
    (hw : ∀ t ∈ Icc a b, 1 ≤ W t)
    (hm : AEStronglyMeasurable R ((volume.restrict (Icc a b)).prod μ))
    (hi : Integrable (fun p => W p.1 * ‖R p‖ ^ 2) ((volume.restrict (Icc a b)).prod μ)) :
    MemLp R 2 ((volume.restrict (Icc a b)).prod μ) := by
  have ht : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod μ, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hs : Continuous (fun z : Row => ‖z‖ ^ 2) := continuous_id.norm.pow 2
  refine (memLp_two_iff_integrable_sq_norm hm).mpr
    (Integrable.mono' hi (hs.comp_aestronglyMeasurable hm) ?_)
  filter_upwards [ht] with p hp
  change ‖‖R p‖ ^ 2‖ ≤ W p.1 * ‖R p‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_left (sq_nonneg _) (hw _ hp)

private theorem evaluate_frame {a b : ℝ} (hab : a < b) (R C : ℝ → Row)
    (hmx : AEStronglyMeasurable R (volume.restrict (Icc a b)))
    (hmc : AEStronglyMeasurable C (volume.restrict (Icc a b)))
    (hic : IntegrableOn (fun t => ‖C t‖ ^ 2) (Icc a b)) :
    ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsOpen U →
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) z) →
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) z) →
      (∀ z ∈ U, ContDiffAt ℝ 2 w z) →
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
      let r := fun j y => d j w y + B j y * w y - w y * A j y
      (∀ y ∈ U, ‖w y‖ = 1) →
      (∀ y ∈ U, B 0 y = 0) →
      (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) →
      (∀ y ∈ U, r 0 y = 0) →
      let F := fun (D : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) i j =>
        d i (D j) y - d j (D i) y + D i y * D j y - D j y * D i y
      let ℓ := fun t : ℝ => t • e 0
      (∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
        R t j = r j (ℓ t) ∧ C t j = F A (ℓ t) 0 j) →
    let W := fun t : ℝ => 1 + t - a
    (∀ t ∈ Icc a b, R t 0 = 0) ∧
    IntegrableOn (fun t => W t * ‖R t‖ ^ 2) (Icc a b) ∧
    (∫ t in Icc a b, W t * ‖R t‖ ^ 2) ≤
      (W b) ^ 2 * ‖R b‖ ^ 2 + ∫ t in Icc a b, (W t) ^ 3 * ‖C t‖ ^ 2 := by
  intro A B w U hU hA hB hw e d r hn hb hc hr F ℓ hline W
  have hw₁ : Continuous W := (continuous_const.add continuous_id).sub continuous_const
  have hw₃ : Continuous (fun t => (W t) ^ 3) := hw₁.pow 3
  have hWa : W a = 1 := add_sub_cancel_right 1 a
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hℓ : MapsTo ℓ (Icc a b) U := fun t ht => (hline t ht).1
  have he (t : ℝ) (ht : t ∈ Icc a b) (j : Fin 4) :
      R t j = r j (ℓ t) ∧ C t j = F A (ℓ t) 0 j :=
    (hline t ht).2 j
  have hz : ∀ t ∈ Icc a b, R t 0 = 0 := by
    intro t ht
    exact (he t ht 0).1.trans (hr _ (hℓ ht))
  have hcont : ContinuousOn (fun t => R t) (Icc a b) := by
    have hpath : Continuous ℓ := continuous_id.smul continuous_const
    have htube := (residual_continuous A B w e U hA hB hw).comp hpath.continuousOn hℓ
    refine htube.congr ?_
    intro t ht
    apply PiLp.ext
    intro j
    exact (he t ht j).1
  have hi : IntegrableOn (fun t => W t * ‖R t‖ ^ 2) (Icc a b) :=
    (hw₁.continuousOn.mul (hcont.norm.pow 2)).integrableOn_Icc
  have hsR := split_weight (a := a) (b := b) W hw₁ (fun t => R t) hmx
    (hcont.norm.pow 2).integrableOn_Icc
  have hsC := split_weight (a := a) (b := b) (fun t => (W t) ^ 3) hw₃
    (fun t => C t) hmc hic
  refine ⟨hz, hi, le_trans (le_add_of_nonneg_right (sq_nonneg ‖R a‖)) ?_⟩
  refine sum_components a b W hWa (fun t => R t) (fun t => C t) hsR hsC ?_
  intro j
  refine transport_component hab W (fun t => R t j) (fun t => C t j)
    (fun t => r j (ℓ t)) (fun t => F A (ℓ t) 0 j) (fun t ht => he t ht j) ?_
  have hpath : ∀ t ∈ Icc a b, (0 : X) + t • e 0 ∈ U := by
    intro t ht
    rw [zero_add]
    exact hℓ ht
  have h := one_weighted_temporal_primitive_controls_every_actual_mixed_row
    A B w U hU hA hB hw hn hb hc hr (0 : X) a b hab hpath j a ha
  simpa only [zero_add] using h

theorem the_cubic_curvature_moment_uses_the_actual_frame_at_each_base_point :
  ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
    (a b : ℝ), a < b →
    let ν := (volume.restrict (Icc a b)).prod μ
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    ∀ R C : ℝ × Y → V, AEStronglyMeasurable R ν →
    MemLp (fun x => R (b, x)) 2 μ → MemLp C 2 ν →
    (∀ᵐ x ∂μ, ∃ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsOpen U ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) z) ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) z) ∧
      (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
      let r := fun j y => d j w y + B j y * w y - w y * A j y
      (∀ y ∈ U, ‖w y‖ = 1) ∧
      (∀ y ∈ U, B 0 y = 0) ∧
      (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) ∧
      (∀ y ∈ U, r 0 y = 0) ∧
      let F := fun (D : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) i j =>
        d i (D j) y - d j (D i) y + D i y * D j y - D j y * D i y
      let ℓ := fun t : ℝ => t • e 0
      ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
        R (t, x) j = r j (ℓ t) ∧ C (t, x) j = F A (ℓ t) 0 j) →
    let W := fun t : ℝ => 1 + t - a
    MemLp R 2 ν ∧ (∀ᵐ p ∂ν, R p 0 = 0) ∧
    Integrable (fun p => W p.1 * ‖R p‖ ^ 2) ν ∧
    (∫ p, W p.1 * ‖R p‖ ^ 2 ∂ν) ≤
      (W b) ^ 2 * (∫ x, ‖R (b, x)‖ ^ 2 ∂μ) +
        ∫ p, (W p.1) ^ 3 * ‖C p‖ ^ 2 ∂ν := by
  intro Y _ μ _ a b hab ν V R C hmeas h₀ hC hframes W
  let τ := volume.restrict (Icc a b)
  let L := fun p : ℝ × Y => W p.1 * ‖R p‖ ^ 2
  let H := fun p : ℝ × Y => (W p.1) ^ 3 * ‖C p‖ ^ 2
  have hw₁ : Continuous W := (continuous_const.add continuous_id).sub continuous_const
  have hw₃ : Continuous (fun t => (W t) ^ 3) := hw₁.pow 3
  have hW : ∀ t ∈ Icc a b, 1 ≤ W t := by
    intro t ht
    change 1 ≤ 1 + t - a
    linarith only [ht.1]
  have hh : Integrable H ν :=
    slab_weight (a := a) (b := b) (μ := μ) (fun t => (W t) ^ 3) hw₃ C hC
  have hbnd : Integrable (fun x => ‖R (b, x)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm h₀.aestronglyMeasurable).mp h₀
  have hci := (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mp hC
  let g := fun x => (W b) ^ 2 * ‖R (b, x)‖ ^ 2 + ∫ t, H (t, x) ∂τ
  have hg : Integrable g μ := (hbnd.const_mul _).add hh.integral_prod_right
  -- No measurable choice of frames is required. Fix one spatial point
  -- before evaluating the temporal primitive and summing its four rows.
  have hlines : ∀ᵐ x ∂μ,
      (∀ t ∈ Icc a b, R (t, x) 0 = 0) ∧
      Integrable (fun t => L (t, x)) τ ∧
      (∫ t, L (t, x) ∂τ) ≤ g x := by
    filter_upwards [hframes, hmeas.prodMk_right, hC.aestronglyMeasurable.prodMk_right,
      hci.prod_left_ae] with x hx hmx hmc hic
    obtain ⟨A, B, w, U, hU, hA, hB, hw, hn, hb, hc, hr, hline⟩ := hx
    exact evaluate_frame hab (fun t => R (t, x)) (fun t => C (t, x)) hmx hmc hic
      A B w U hU hA hB hw hn hb hc hr hline
  have hzero : ∀ᵐ p ∂ν, R p 0 = 0 := by
    have ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have hx : ∀ᵐ p ∂ν, ∀ t ∈ Icc a b, R (t, p.2) 0 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae (hlines.mono fun _ h => h.1)
    filter_upwards [ht, hx] with p hp hpx
    exact hpx _ hp
  have hlm : AEStronglyMeasurable L ν := by
    have hm : Measurable (fun p : ℝ × Y => W p.1) := hw₁.measurable.comp measurable_fst
    have hs : Continuous (fun z : Row => ‖z‖ ^ 2) := continuous_id.norm.pow 2
    exact hm.aestronglyMeasurable.mul (hs.comp_aestronglyMeasurable hmeas)
  have hl : Integrable L ν := by
    refine integrable_from_lines (a := a) (b := b) L g hlm hg ?_
      (hlines.mono fun _ h => h.2.1) (hlines.mono fun _ h => h.2.2)
    intro x t ht
    exact mul_nonneg (zero_le_one.trans (hW t ht)) (sq_nonneg _)
  have hR := remove_weight (μ := μ) W R hW hmeas hl
  refine ⟨hR, hzero, hl, ?_⟩
  have hi := integrate_lines (τ := τ) (μ := μ) L H (fun _ => 0)
    (fun x => ‖R (b, x)‖ ^ 2) ((W b) ^ 2) hl hh (integrable_zero Y ℝ μ) hbnd
    (hlines.mono fun _ h => by rw [add_zero]; exact h.2.2)
  rw [integral_zero, add_zero] at hi
  exact hi

private theorem checkedExpected :
  ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
    (a b : ℝ), a < b →
    let ν := (volume.restrict (Icc a b)).prod μ
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    ∀ R C : ℝ × Y → V, AEStronglyMeasurable R ν →
    MemLp (fun x => R (b, x)) 2 μ → MemLp C 2 ν →
    (∀ᵐ x ∂μ, ∃ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsOpen U ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) z) ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) z) ∧
      (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
      let r := fun j y => d j w y + B j y * w y - w y * A j y
      (∀ y ∈ U, ‖w y‖ = 1) ∧
      (∀ y ∈ U, B 0 y = 0) ∧
      (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) ∧
      (∀ y ∈ U, r 0 y = 0) ∧
      let F := fun (D : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) i j =>
        d i (D j) y - d j (D i) y + D i y * D j y - D j y * D i y
      let ℓ := fun t : ℝ => t • e 0
      ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
        R (t, x) j = r j (ℓ t) ∧ C (t, x) j = F A (ℓ t) 0 j) →
    let W := fun t : ℝ => 1 + t - a
    MemLp R 2 ν ∧ (∀ᵐ p ∂ν, R p 0 = 0) ∧
    Integrable (fun p => W p.1 * ‖R p‖ ^ 2) ν ∧
    (∫ p, W p.1 * ‖R p‖ ^ 2 ∂ν) ≤
      (W b) ^ 2 * (∫ x, ‖R (b, x)‖ ^ 2 ∂μ) +
        ∫ p, (W p.1) ^ 3 * ‖C p‖ ^ 2 ∂ν := the_cubic_curvature_moment_uses_the_actual_frame_at_each_base_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCubicCurvatureMomentUsesTheActualFrameAtEachBasePoint
