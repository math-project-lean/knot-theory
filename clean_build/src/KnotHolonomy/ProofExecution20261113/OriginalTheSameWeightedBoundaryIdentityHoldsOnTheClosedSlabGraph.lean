import KnotHolonomy.ProofExecution20261113.OriginalTheTemporalMetricRowHasItsExactWeightedBoundaryCancellation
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
open OriginalTheTemporalMetricRowHasItsExactWeightedBoundaryCancellation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedBoundaryIdentityHoldsOnTheClosedSlabGraph

universe u

private abbrev E := Quaternion ℝ
private abbrev F := PiLp 2 (fun _ : Fin 4 => E)

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  {a b : ℝ}

private abbrev slab (μ : Measure X) (a b : ℝ) :=
  (volume.restrict (Icc a b)).prod μ

private abbrev Values (μ : Measure X) (a b : ℝ) :=
  Lp E 2 (slab μ a b)

private abbrev Forms (μ : Measure X) (a b : ℝ) :=
  Lp F 2 (slab μ a b)

private abbrev PairSpace (μ : Measure X) (a b : ℝ) :=
  WithLp 2 (Values μ a b × Forms μ a b)


private theorem multiplier
    (h : ℝ → ℝ) (hc : Continuous h) :
    ∃ T : Values μ a b →L[ℝ] Values μ a b,
      ∀ u, ⇑(T u) =ᵐ[slab μ a b] fun p => h p.1 • u p := by
  let ν := slab μ a b
  let w : ℝ × X → ℝ := fun p => h p.1
  have hw : MemLp w ⊤ ν := by
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
      hc.continuousOn
    have ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Icc)
    exact memLp_top_of_bound (hc.measurable.comp measurable_fst).aestronglyMeasurable
      C (ht.mono fun p hp => hC p.1 hp)
  let v := hw.toLp w
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let T : Values μ a b →L[ℝ] Values μ a b := L.holderL ν ⊤ 2 2 v
  refine ⟨T, ?_⟩
  intro u
  have ht : ⇑(T u) =ᵐ[ν] fun p => L (v p) (u p) :=
    L.coeFn_holder (r := 2) v u
  have hv : ⇑v =ᵐ[ν] w := hw.coeFn_toLp
  filter_upwards [ht, hv] with p hp he
  exact hp.trans (congrArg (fun c : ℝ => c • u p) he)

private def timeProjection : F →L[ℝ] E :=
  PiLp.proj 2 (fun _ : Fin 4 => E) 0

private def timePart (μ : Measure X) (a b : ℝ) :
    PairSpace μ a b →L[ℝ] Values μ a b :=
  (timeProjection.compLpL 2 (slab μ a b)).comp
    (WithLp.sndL 2 ℝ (Values μ a b) (Forms μ a b))

omit [SigmaFinite μ] in
private theorem timePart_ae (q : PairSpace μ a b) :
    ⇑(timePart μ a b q) =ᵐ[slab μ a b] fun p => q.snd p 0 :=
  timeProjection.coeFn_compLpL q.snd

omit [SigmaFinite μ] in
private theorem read_pair
    (u v : Values μ a b) (g : ℝ × X → ℝ)
    (he : ∀ᵐ p ∂slab μ a b, ⟪u p, v p⟫_ℝ = g p) :
    Integrable g (slab μ a b) ∧
      (∫ p, g p ∂slab μ a b) = ⟪u, v⟫_ℝ := by
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) u v).congr he, ?_⟩
  rw [L2.inner_def]
  exact (integral_congr_ae he).symm

omit [SigmaFinite μ] in
private theorem read_row
    (h : ℝ → ℝ) (T : Values μ a b →L[ℝ] Values μ a b)
    (hT : ∀ u, ⇑(T u) =ᵐ[slab μ a b] fun p => h p.1 • u p)
    (q : PairSpace μ a b) :
    Integrable (fun p => h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ) (slab μ a b) ∧
      (∫ p, h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ ∂slab μ a b) =
        ⟪timePart μ a b q, T q.fst⟫_ℝ := by
  apply read_pair
  filter_upwards [timePart_ae q, hT q.fst] with p hp ht
  rw [hp, ht, real_inner_smul_right]

omit [SigmaFinite μ] in
private theorem read_square
    (k : ℝ → ℝ) (S : Values μ a b →L[ℝ] Values μ a b)
    (hS : ∀ u, ⇑(S u) =ᵐ[slab μ a b] fun p => k p.1 • u p)
    (q : PairSpace μ a b) :
    Integrable (fun p => k p.1 * ‖q.fst p‖ ^ 2) (slab μ a b) ∧
      (∫ p, k p.1 * ‖q.fst p‖ ^ 2 ∂slab μ a b) =
        ⟪q.fst, S q.fst⟫_ℝ := by
  apply read_pair
  filter_upwards [hS q.fst] with p hp
  rw [hp, real_inner_smul_right, real_inner_self_eq_norm_sq]

omit [SigmaFinite μ] in
private theorem extend_identity
    (raw : Submodule ℝ (PairSpace μ a b))
    (T S : Values μ a b →L[ℝ] Values μ a b)
    (hr : ∀ z ∈ raw, 2 * ⟪timePart μ a b z, T z.fst⟫_ℝ = -⟪z.fst, S z.fst⟫_ℝ)
    (q : PairSpace μ a b) (hq : q ∈ raw.topologicalClosure) :
    2 * ⟪timePart μ a b q, T q.fst⟫_ℝ = -⟪q.fst, S q.fst⟫_ℝ := by
  have hf : Continuous (fun z : PairSpace μ a b => z.fst) :=
    (WithLp.fstL 2 ℝ (Values μ a b) (Forms μ a b)).continuous
  have hl : Continuous (fun z : PairSpace μ a b =>
      2 * ⟪timePart μ a b z, T z.fst⟫_ℝ) :=
    continuous_const.mul ((timePart μ a b).continuous.inner (T.continuous.comp hf))
  have hu : Continuous (fun z : PairSpace μ a b => -⟪z.fst, S z.fst⟫_ℝ) :=
    (hf.inner (S.continuous.comp hf)).neg
  have hsub : (raw : Set (PairSpace μ a b)) ⊆
      {z | 2 * ⟪timePart μ a b z, T z.fst⟫_ℝ = -⟪z.fst, S z.fst⟫_ℝ} :=
    fun z hz => hr z hz
  exact closure_minimal hsub (isClosed_eq hl hu) hq

theorem the_same_weighted_boundary_identity_holds_on_the_closed_slab_graph :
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
      ∀ (h k : ℝ → ℝ), (∀ t, HasDerivAt h (k t) t) → Continuous k →
        Integrable (fun p => h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ) ν ∧
        Integrable (fun p => k p.1 * ‖q.fst p‖ ^ 2) ν ∧
        2 * (∫ p, h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ ∂ν) =
          -(∫ p, k p.1 * ‖q.fst p‖ ^ 2 ∂ν) := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw q hq h k hh hk
  have hc : Continuous h :=
    continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  obtain ⟨T, hT⟩ := multiplier (μ := μ) (a := a) (b := b) h hc
  obtain ⟨S, hS⟩ := multiplier (μ := μ) (a := a) (b := b) k hk
  obtain ⟨hi, hi'⟩ := read_row h T hT q
  obtain ⟨hj, hj'⟩ := read_square k S hS q
  refine ⟨hi, hj, ?_⟩
  rw [hi', hj']
  refine extend_identity raw T S ?_ q hq
  intro z hz
  have hr := (the_temporal_metric_row_has_its_exact_weighted_boundary_cancellation
    X μ a b B A hab hBA z (hraw z hz) h k hh hk).2.2
  rw [← (read_row h T hT z).2, ← (read_square k S hS z).2]
  exact hr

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
      ∀ (h k : ℝ → ℝ), (∀ t, HasDerivAt h (k t) t) → Continuous k →
        Integrable (fun p => h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ) ν ∧
        Integrable (fun p => k p.1 * ‖q.fst p‖ ^ 2) ν ∧
        2 * (∫ p, h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ ∂ν) =
          -(∫ p, k p.1 * ‖q.fst p‖ ^ 2 ∂ν) := the_same_weighted_boundary_identity_holds_on_the_closed_slab_graph.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedBoundaryIdentityHoldsOnTheClosedSlabGraph
