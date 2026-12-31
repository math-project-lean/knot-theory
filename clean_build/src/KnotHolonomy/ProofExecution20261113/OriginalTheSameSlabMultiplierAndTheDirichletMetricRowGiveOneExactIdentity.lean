import KnotHolonomy.ProofExecution20261113.OriginalOneClosedSlabProjectionTestsItsOwnTemporalMultiplier
import KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedBoundaryIdentityHoldsOnTheClosedSlabGraph
import Mathlib.MeasureTheory.Function.Holder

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

open Filter MeasureTheory Set
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalOneClosedSlabProjectionTestsItsOwnTemporalMultiplier
open OriginalTheSameWeightedBoundaryIdentityHoldsOnTheClosedSlabGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSlabMultiplierAndTheDirichletMetricRowGiveOneExactIdentity

universe u

private abbrev Fiber := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)

section IntegralRows

variable {X : Type u} [MeasurableSpace X]

private theorem weighted_square
    (μ : Measure X) [SigmaFinite μ] (a b : ℝ)
    (η : ℝ → ℝ) (hη : Continuous η)
    (r : Lp Fiber 2 ((volume.restrict (Icc a b)).prod μ)) :
    Integrable (fun p => η p.1 * ‖r p‖ ^ 2) ((volume.restrict (Icc a b)).prod μ) := by
  let ν := (volume.restrict (Icc a b)).prod μ
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hη.continuousOn
  have ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hb : ∀ᵐ p ∂ν, ‖η p.1‖ ≤ C := ht.mono fun p hp => hC p.1 hp
  have hs : Integrable (fun p => ‖r p‖ ^ 2) ν := by
    apply (L2.integrable_inner (𝕜 := ℝ) r r).congr
    exact Eventually.of_forall fun p => real_inner_self_eq_norm_sq (r p)
  exact hs.bdd_mul (hη.measurable.comp measurable_fst).aestronglyMeasurable hb

variable {ν : Measure (ℝ × X)}

private theorem expand_form
    (η : ℝ → ℝ) (f r v : Lp Fiber 2 ν)
    (he : ∀ᵐ p ∂ν, f p = r p + v p)
    (hs : Integrable (fun p => η p.1 * ‖r p‖ ^ 2) ν)
    (hv : Integrable (fun p => η p.1 * ⟪r p, v p⟫_ℝ) ν) :
    (∫ p, η p.1 * ⟪r p, f p⟫_ℝ ∂ν) =
      (∫ p, η p.1 * ‖r p‖ ^ 2 ∂ν) + (∫ p, η p.1 * ⟪r p, v p⟫_ℝ ∂ν) := by
  rw [← integral_add hs hv]
  apply integral_congr_ae
  filter_upwards [he] with p hp
  rw [hp, inner_add_right, real_inner_self_eq_norm_sq, mul_add]

private theorem expand_time
    (h : ℝ → ℝ) (f r v : Lp Fiber 2 ν) (u : Lp (Quaternion ℝ) 2 ν)
    (he : ∀ᵐ p ∂ν, f p = r p + v p)
    (hr : Integrable (fun p => h p.1 * ⟪r p 0, u p⟫_ℝ) ν)
    (hv : Integrable (fun p => h p.1 * ⟪v p 0, u p⟫_ℝ) ν) :
    (∫ p, h p.1 * ⟪f p 0, u p⟫_ℝ ∂ν) =
      (∫ p, h p.1 * ⟪r p 0, u p⟫_ℝ ∂ν) + (∫ p, h p.1 * ⟪v p 0, u p⟫_ℝ ∂ν) := by
  rw [← integral_add hr hv]
  apply integral_congr_ae
  filter_upwards [he] with p hp
  rw [hp, PiLp.add_apply, inner_add_left, mul_add]

end IntegralRows

private theorem cancel_rows (s t x y z : ℝ)
    (hxy : x + y = 0) (hz : 2 * z = -t) :
    s - (1 / 2 : ℝ) * t = s + x + (y + z) := by
  linarith

theorem the_same_slab_multiplier_and_the_dirichlet_metric_row_give_one_exact_identity :
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∀ S : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (S f), q.snd⟫_ℝ = 0) →
    ∀ η h k : ℝ → ℝ, (∀ t, HasDerivAt η (h t) t) →
      (∀ t, HasDerivAt h (k t) t) → Continuous k →
      (∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
        q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0) →
      ∀ f : Y,
        let u := J (S f)
        let v := D (S f)
        let r := f - v
        ‖r‖ ≤ ‖f‖ ∧ ‖u‖ ≤ (b - a) * ‖f‖ ∧
        (∫ p, η p.1 * ‖r p‖ ^ 2 ∂ν) -
          (1 / 2 : ℝ) * (∫ p, k p.1 * ‖u p‖ ^ 2 ∂ν) =
        (∫ p, η p.1 * ⟪r p, f p⟫_ℝ ∂ν) +
          (∫ p, h p.1 * ⟪f p 0, u p⟫_ℝ ∂ν) := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D S hS
    η h k hη hh hk hm f u v r
  have cη : Continuous η := continuous_iff_continuousAt.mpr fun t => (hη t).continuousAt
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  obtain ⟨hres, hval, iv, ir, orth⟩ :=
    one_closed_slab_projection_tests_its_own_temporal_multiplier
      X μ a b B A hab hBA raw hraw S hS η h cη ch hm f
  obtain ⟨it, _, metric⟩ :=
    the_same_weighted_boundary_identity_holds_on_the_closed_slab_graph
      X μ a b B A hab hBA raw hraw (S f).val (S f).property h k hh hk
  refine ⟨hres, hval, ?_⟩
  have he : ∀ᵐ p ∂ν, f p = r p + v p := by
    have hsum : r + v = f := sub_add_cancel f v
    have hpoint := Lp.coeFn_add r v
    rw [hsum] at hpoint
    exact hpoint
  have hs := weighted_square μ a b η cη r
  rw [expand_form η f r v he hs iv, expand_time h f r v u he ir it]
  exact cancel_rows _ _ _ _ _ orth metric

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∀ S : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (S f), q.snd⟫_ℝ = 0) →
    ∀ η h k : ℝ → ℝ, (∀ t, HasDerivAt η (h t) t) →
      (∀ t, HasDerivAt h (k t) t) → Continuous k →
      (∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
        q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0) →
      ∀ f : Y,
        let u := J (S f)
        let v := D (S f)
        let r := f - v
        ‖r‖ ≤ ‖f‖ ∧ ‖u‖ ≤ (b - a) * ‖f‖ ∧
        (∫ p, η p.1 * ‖r p‖ ^ 2 ∂ν) -
          (1 / 2 : ℝ) * (∫ p, k p.1 * ‖u p‖ ^ 2 ∂ν) =
        (∫ p, η p.1 * ⟪r p, f p⟫_ℝ ∂ν) +
          (∫ p, h p.1 * ⟪f p 0, u p⟫_ℝ ∂ν) := the_same_slab_multiplier_and_the_dirichlet_metric_row_give_one_exact_identity.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSlabMultiplierAndTheDirichletMetricRowGiveOneExactIdentity
