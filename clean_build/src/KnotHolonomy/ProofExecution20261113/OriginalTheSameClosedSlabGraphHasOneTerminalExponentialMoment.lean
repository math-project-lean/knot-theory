import KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedBoundaryIdentityHoldsOnTheClosedSlabGraph
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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
open OriginalTheSameWeightedBoundaryIdentityHoldsOnTheClosedSlabGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameClosedSlabGraphHasOneTerminalExponentialMoment

universe u

private abbrev E := Quaternion ℝ
private abbrev Row := PiLp 2 (fun _ : Fin 4 => E)

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)} {a b : ℝ}

private theorem terminal_derivative (b t : ℝ) :
    HasDerivAt (fun s => Real.exp (s - b)) (Real.exp (t - b)) t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).sub_const b).exp

private theorem terminal_continuous (b : ℝ) :
    Continuous (fun t => Real.exp (t - b)) :=
  continuous_iff_continuousAt.mpr fun t => (terminal_derivative b t).continuousAt

private theorem square_integrable {D : Type} [NormedAddCommGroup D]
    (u : Lp D 2 ν) :
    Integrable (fun p => ‖u p‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)

private theorem weighted_square_integrable {D : Type} [NormedAddCommGroup D]
    (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (h : ℝ → ℝ) (hc : Continuous h) (u : Lp D 2 ν) :
    Integrable (fun p => h p.1 * ‖u p‖ ^ 2) ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb : ∀ᵐ p ∂ν, ‖h p.1‖ ≤ C := hs.mono fun p hp => hC p.1 hp
  exact (square_integrable u).bdd_mul
    (hc.measurable.comp measurable_fst).aestronglyMeasurable hb

private theorem temporal_integrable (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (v : Lp Row 2 ν) :
    Integrable (fun p => Real.exp (p.1 - b) * ‖v p 0‖ ^ 2) ν := by
  let T : Row →L[ℝ] E := PiLp.proj 2 (fun _ : Fin 4 => E) 0
  let z := T.compLpL 2 ν v
  have hz : ⇑z =ᵐ[ν] fun p => v p 0 := T.coeFn_compLpL v
  refine (weighted_square_integrable hs _ (terminal_continuous b) z).congr ?_
  filter_upwards [hz] with p hp
  change Real.exp (p.1 - b) * ‖z p‖ ^ 2 = Real.exp (p.1 - b) * ‖v p 0‖ ^ 2
  rw [hp]

private theorem young_row (u v : E) (h : ℝ) (hh : 0 ≤ h) :
    (-2 : ℝ) * (h * ⟪v, u⟫_ℝ) ≤
      (1 / 2 : ℝ) * (h * ‖u‖ ^ 2) + 2 * (h * ‖v‖ ^ 2) := by
  have hl : -⟪v, u⟫_ℝ ≤ ‖v‖ * ‖u‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm v u)
  have hy : -2 * ⟪v, u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    nlinarith only [hl, sq_nonneg (‖u‖ - 2 * ‖v‖)]
  calc
    _ = h * (-2 * ⟪v, u⟫_ℝ) := by ring
    _ ≤ h * ((1 / 2 : ℝ) * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hy hh
    _ = _ := by ring

private theorem integrated_young
    (f g j : ℝ × X → ℝ)
    (hf : Integrable f ν) (hg : Integrable g ν) (hj : Integrable j ν)
    (he : 2 * (∫ p, j p ∂ν) = -(∫ p, f p ∂ν))
    (hy : ∀ p, -2 * j p ≤ (1 / 2 : ℝ) * f p + 2 * g p) :
    (∫ p, f p ∂ν) ≤ 4 * (∫ p, g p ∂ν) := by
  have hl : (∫ p, -2 * j p ∂ν) ≤
      ∫ p, (1 / 2 : ℝ) * f p + 2 * g p ∂ν :=
    integral_mono (hj.const_mul (-2 : ℝ))
      ((hf.const_mul (1 / 2 : ℝ)).add (hg.const_mul (2 : ℝ))) hy
  rw [integral_add (hf.const_mul (1 / 2 : ℝ)) (hg.const_mul (2 : ℝ)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hl
  linarith only [he, hl]

private theorem terminal_energy
    (u : Lp E 2 ν) (v : Lp Row 2 ν) (h : ℝ → ℝ)
    (hh : ∀ t, 0 ≤ h t)
    (hi : Integrable (fun p => h p.1 * ⟪v p 0, u p⟫_ℝ) ν)
    (hu : Integrable (fun p => h p.1 * ‖u p‖ ^ 2) ν)
    (hv : Integrable (fun p => h p.1 * ‖v p 0‖ ^ 2) ν)
    (he : 2 * (∫ p, h p.1 * ⟪v p 0, u p⟫_ℝ ∂ν) =
      -(∫ p, h p.1 * ‖u p‖ ^ 2 ∂ν)) :
    (∫ p, h p.1 * ‖u p‖ ^ 2 ∂ν) ≤
      4 * (∫ p, h p.1 * ‖v p 0‖ ^ 2 ∂ν) := by
  exact integrated_young _ _ _ hu hv hi he
    (fun p => young_row (u p) (v p 0) (h p.1) (hh p.1))

private theorem weight_compatibility {t : ℝ} (ht : t ∈ Icc a b) :
    (1 + b - a) * Real.exp (t - b) ≤ 1 + t - a := by
  have ha : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hb : 0 ≤ b - t := sub_nonneg.mpr ht.2
  have hw : 0 ≤ 1 + t - a := by linarith only [ha]
  have hx : 1 + b - a ≤ (1 + t - a) * Real.exp (b - t) := by
    calc
      _ ≤ (1 + t - a) * (b - t + 1) := by
        nlinarith only [mul_nonneg ha hb]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hw
  calc
    _ ≤ ((1 + t - a) * Real.exp (b - t)) * Real.exp (t - b) :=
      mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show b - t + (t - b) = 0 by ring,
      Real.exp_zero, mul_one]

private theorem temporal_comparison {t : ℝ} (ht : t ∈ Icc a b) (v : Row) :
    (1 + b - a) * (Real.exp (t - b) * ‖v 0‖ ^ 2) ≤
      (1 + t - a) * ‖v‖ ^ 2 := by
  have hw : 0 ≤ 1 + t - a := by linarith only [ht.1]
  have hv : ‖v 0‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v 0) 2
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (weight_compatibility ht) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hv hw)

private theorem moment_comparison (hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (v : Lp Row 2 ν)
    (ht : Integrable (fun p => Real.exp (p.1 - b) * ‖v p 0‖ ^ 2) ν)
    (hw : Integrable (fun p => (1 + p.1 - a) * ‖v p‖ ^ 2) ν) :
    (1 + b - a) * (∫ p, Real.exp (p.1 - b) * ‖v p 0‖ ^ 2 ∂ν) ≤
      ∫ p, (1 + p.1 - a) * ‖v p‖ ^ 2 ∂ν := by
  rw [← integral_const_mul]
  refine integral_mono_ae (ht.const_mul _) hw ?_
  filter_upwards [hs] with p hp
  exact temporal_comparison hp (v p)

private theorem terminal_factor {R t b : ℝ} (ht : b - R ≤ t) :
    1 ≤ Real.exp R * Real.exp (t - b) := by
  rw [← Real.exp_add]
  exact Real.one_le_exp_iff.mpr (by linarith only [ht])

private theorem terminal_set_measurable (b R : ℝ) :
    MeasurableSet {p : ℝ × X | b - R ≤ p.1} :=
  measurableSet_le measurable_const measurable_fst

private theorem restrict_terminal (u : Lp E 2 ν) (b R : ℝ)
    (hu : Integrable (fun p => Real.exp (p.1 - b) * ‖u p‖ ^ 2) ν) :
    (∫ p in {p : ℝ × X | b - R ≤ p.1}, ‖u p‖ ^ 2 ∂ν) ≤
      Real.exp R * (∫ p, Real.exp (p.1 - b) * ‖u p‖ ^ 2 ∂ν) := by
  let s := {p : ℝ × X | b - R ≤ p.1}
  let f : ℝ × X → ℝ := fun p => Real.exp (p.1 - b) * ‖u p‖ ^ 2
  have hf : Integrable f ν := hu
  have hp : 0 ≤ᵐ[ν] f := by
    filter_upwards with p
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hm : ∀ᵐ p ∂ν.restrict s, p ∈ s :=
    ae_restrict_mem (terminal_set_measurable b R)
  calc
    _ ≤ ∫ p in s, Real.exp R * f p ∂ν := by
      refine integral_mono_ae (square_integrable u).restrict
        (hf.restrict.const_mul _) ?_
      filter_upwards [hm] with p h
      have ht : b - R ≤ p.1 := h
      calc
        ‖u p‖ ^ 2 = 1 * ‖u p‖ ^ 2 := (one_mul _).symm
        _ ≤ (Real.exp R * Real.exp (p.1 - b)) * ‖u p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (terminal_factor ht) (sq_nonneg _)
        _ = Real.exp R * f p := mul_assoc _ _ _
    _ = Real.exp R * (∫ p in s, f p ∂ν) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hf hp) (Real.exp_pos R).le

private theorem combine_terminal_bounds
    (D L U V M R : ℝ) (hD : 0 ≤ D)
    (hL : L ≤ Real.exp R * U) (hU : U ≤ 4 * V) (hV : D * V ≤ M) :
    D * L ≤ 4 * Real.exp R * M := by
  have he := (Real.exp_pos R).le
  calc
    _ ≤ D * (Real.exp R * U) := mul_le_mul_of_nonneg_left hL hD
    _ ≤ D * (Real.exp R * (4 * V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU he) hD
    _ = 4 * Real.exp R * (D * V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (mul_nonneg (by norm_num) he)

theorem the_same_closed_slab_graph_has_one_terminal_exponential_moment :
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
    ∀ q : W, q ∈ raw.topologicalClosure →
      let Wt := fun t : ℝ => 1 + t - a
      let Ht := fun t : ℝ => Real.exp (t - b)
      Integrable (fun p => Wt p.1 * ‖q.snd p‖ ^ 2) ν ∧
      (∫ p, Ht p.1 * ‖q.fst p‖ ^ 2 ∂ν) ≤
        4 * (∫ p, Ht p.1 * ‖q.snd p 0‖ ^ 2 ∂ν) ∧
      ∀ R : ℝ, 0 ≤ R →
        Wt b * (∫ p in {p : ℝ × X | b - R ≤ p.1}, ‖q.fst p‖ ^ 2 ∂ν) ≤
          4 * Real.exp R * (∫ p, Wt p.1 * ‖q.snd p‖ ^ 2 ∂ν) := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw q hq Wt Ht
  have hs : ∀ᵐ p ∂ν, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hc : Continuous Wt :=
    (continuous_const.add continuous_id).sub continuous_const
  have hw := weighted_square_integrable hs Wt hc q.snd
  have ht : Integrable (fun p => Ht p.1 * ‖q.snd p 0‖ ^ 2) ν :=
    temporal_integrable hs q.snd
  obtain ⟨hi, hu, he⟩ :=
    the_same_weighted_boundary_identity_holds_on_the_closed_slab_graph
      X μ a b B A hab hBA raw hraw q hq Ht Ht
      (terminal_derivative b) (terminal_continuous b)
  have henergy := terminal_energy q.fst q.snd Ht
    (fun _ => (Real.exp_pos _).le) hi hu ht he
  refine ⟨hw, henergy, ?_⟩
  intro R _hR
  have hb : 0 ≤ Wt b := by
    change 0 ≤ 1 + b - a
    linarith only [hab]
  exact combine_terminal_bounds (Wt b) _ _ _ _ R hb
    (restrict_terminal q.fst b R hu) henergy (moment_comparison hs q.snd ht hw)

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
    ∀ q : W, q ∈ raw.topologicalClosure →
      let Wt := fun t : ℝ => 1 + t - a
      let Ht := fun t : ℝ => Real.exp (t - b)
      Integrable (fun p => Wt p.1 * ‖q.snd p‖ ^ 2) ν ∧
      (∫ p, Ht p.1 * ‖q.fst p‖ ^ 2 ∂ν) ≤
        4 * (∫ p, Ht p.1 * ‖q.snd p 0‖ ^ 2 ∂ν) ∧
      ∀ R : ℝ, 0 ≤ R →
        Wt b * (∫ p in {p : ℝ × X | b - R ≤ p.1}, ‖q.fst p‖ ^ 2 ∂ν) ≤
          4 * Real.exp R * (∫ p, Wt p.1 * ‖q.snd p‖ ^ 2 ∂ν) := the_same_closed_slab_graph_has_one_terminal_exponential_moment.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameClosedSlabGraphHasOneTerminalExponentialMoment
