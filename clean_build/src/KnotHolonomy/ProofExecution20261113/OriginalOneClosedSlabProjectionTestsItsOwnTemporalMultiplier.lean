import KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedSlabPairSatisfiesEveryFirstAndAdjointQuaternionTest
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
open OriginalOneCorrectedSlabPairSatisfiesEveryFirstAndAdjointQuaternionTest

namespace KnotHolonomy.ProofExecution20261113.OriginalOneClosedSlabProjectionTestsItsOwnTemporalMultiplier

universe u

private abbrev Q := Quaternion ℝ
private abbrev Fiber := PiLp 2 (fun _ : Fin 4 => Q)

section Multipliers

variable {X : Type u} [MeasurableSpace X]

private theorem compact_weight
    (μ : Measure X) [SigmaFinite μ] (a b : ℝ)
    (c : ℝ → ℝ) (hc : Continuous c) :
    MemLp (fun p : ℝ × X => c p.1) ⊤ ((volume.restrict (Icc a b)).prod μ) := by
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hc.continuousOn
  have htime : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod μ, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  refine memLp_top_of_bound
    (hc.measurable.comp measurable_fst).aestronglyMeasurable K ?_
  exact htime.mono fun p hp => hK p.1 hp

variable {ν : Measure (ℝ × X)}

private theorem weighted_vector
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ → ℝ) (hc : MemLp (fun p : ℝ × X => c p.1) ⊤ ν)
    (x : Lp E 2 ν) :
    ∃ z : Lp E 2 ν, ⇑z =ᵐ[ν] fun p => c p.1 • x p := by
  let y : ℝ × X → E := fun p => c p.1 • x p
  have hy : MemLp y 2 ν := hc.smul (r := 2) (Lp.memLp x)
  exact ⟨hy.toLp y, hy.coeFn_toLp⟩

private theorem weighted_coordinate
    (h : ℝ → ℝ) (hh : MemLp (fun p : ℝ × X => h p.1) ⊤ ν)
    (r : Lp Fiber 2 ν) :
    ∃ y : Lp Q 2 ν, ⇑y =ᵐ[ν] fun p => h p.1 • r p 0 := by
  let P : Fiber →L[ℝ] Q := PiLp.proj 2 (fun _ : Fin 4 => Q) 0
  let x := P.compLp r
  have hx : ⇑x =ᵐ[ν] fun p => r p 0 := P.coeFn_compLp r
  obtain ⟨y, hy⟩ := weighted_vector h hh x
  refine ⟨y, ?_⟩
  filter_upwards [hy, hx] with p hp he
  exact hp.trans (congrArg (fun z : Q => h p.1 • z) he)

private theorem weighted_pairing
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : Lp E 2 ν) (c : ℝ → ℝ) (x : ℝ × X → E)
    (hz : ⇑z =ᵐ[ν] fun p => c p.1 • x p)
    (v : Lp E 2 ν) :
    Integrable (fun p => c p.1 * ⟪x p, v p⟫_ℝ) ν ∧
    (∫ p, c p.1 * ⟪x p, v p⟫_ℝ ∂ν) = ⟪z, v⟫_ℝ := by
  have he : ∀ᵐ p ∂ν, ⟪z p, v p⟫_ℝ = c p.1 * ⟪x p, v p⟫_ℝ := by
    filter_upwards [hz] with p hp
    rw [hp, real_inner_smul_left]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) z v).congr he, ?_⟩
  rw [L2.inner_def]
  exact (integral_congr_ae he).symm

end Multipliers

-- Only the temporal entry sees the derivative of the weight.
private theorem temporal_sum (r : Fiber) (d : ℝ) (u : Q) :
    (∑ i : Fin 4, ⟪r i, if i = 0 then d • u else 0⟫_ℝ) =
      d * ⟪r 0, u⟫_ℝ := by
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp [real_inner_smul_right]
  · intro i _ hi
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem split_fiber (r v w : Fiber) (u : Q) (c d : ℝ)
    (he : ∀ i : Fin 4, w i = c • v i + if i = 0 then d • u else 0) :
    ⟪r, w⟫_ℝ = c * ⟪r, v⟫_ℝ + d * ⟪r 0, u⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  calc
    _ = ∑ i : Fin 4,
        (c * ⟪r i, v i⟫_ℝ + ⟪r i, if i = 0 then d • u else 0⟫_ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he i, inner_add_right, real_inner_smul_right]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, temporal_sum]

section RawTests

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}

private abbrev GraphPair (ν : Measure (ℝ × X)) :=
  WithLp 2 (Lp Q 2 ν × Lp Fiber 2 ν)

private theorem split_integral
    (r : Lp Fiber 2 ν) (η h : ℝ → ℝ)
    (q q' : GraphPair ν)
    (he : ∀ᵐ p ∂ν, ∀ i : Fin 4,
      q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0)
    (hv : Integrable (fun p => η p.1 * ⟪r p, q.snd p⟫_ℝ) ν)
    (hu : Integrable (fun p => h p.1 * ⟪r p 0, q.fst p⟫_ℝ) ν) :
    ⟪r, q'.snd⟫_ℝ =
      (∫ p, η p.1 * ⟪r p, q.snd p⟫_ℝ ∂ν) +
      (∫ p, h p.1 * ⟪r p 0, q.fst p⟫_ℝ ∂ν) := by
  rw [L2.inner_def, ← integral_add hv hu]
  apply integral_congr_ae
  filter_upwards [he] with p hp
  exact split_fiber (r p) (q.snd p) (q'.snd p) (q.fst p) (η p.1) (h p.1) hp

private theorem raw_identity
    (raw : Submodule ℝ (GraphPair ν))
    (r : Lp Fiber 2 ν) (hr : ∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0)
    (η h : ℝ → ℝ)
    (hm : ∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
      q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0)
    (z : Lp Fiber 2 ν) (hz : ⇑z =ᵐ[ν] fun p => η p.1 • r p)
    (y : Lp Q 2 ν) (hy : ⇑y =ᵐ[ν] fun p => h p.1 • r p 0)
    (q : GraphPair ν) (hq : q ∈ raw) :
    ⟪z, q.snd⟫_ℝ + ⟪y, q.fst⟫_ℝ = 0 := by
  obtain ⟨q', hq', he⟩ := hm q hq
  obtain ⟨hv, hv'⟩ := weighted_pairing z η (⇑r) hz q.snd
  obtain ⟨hu, hu'⟩ := weighted_pairing y h (fun p => r p 0) hy q.fst
  calc
    _ = (∫ p, η p.1 * ⟪r p, q.snd p⟫_ℝ ∂ν) +
        (∫ p, h p.1 * ⟪r p 0, q.fst p⟫_ℝ ∂ν) := by rw [hv', hu']
    _ = ⟪r, q'.snd⟫_ℝ := (split_integral r η h q q' he hv hu).symm
    _ = 0 := hr q' hq'

private theorem limit_identity
    (z : Lp Fiber 2 ν) (y : Lp Q 2 ν)
    (u : Lp Q 2 ν) (v : Lp Fiber 2 ν)
    (q : ℕ → GraphPair ν)
    (hu : Tendsto (fun n => (q n).fst) atTop (𝓝 u))
    (hv : Tendsto (fun n => (q n).snd) atTop (𝓝 v))
    (he : ∀ n, ⟪z, (q n).snd⟫_ℝ + ⟪y, (q n).fst⟫_ℝ = 0) :
    ⟪z, v⟫_ℝ + ⟪y, u⟫_ℝ = 0 := by
  have hz : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
  have hy : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
  have ht : Tendsto (fun n => ⟪z, (q n).snd⟫_ℝ) atTop (𝓝 ⟪z, v⟫_ℝ) :=
    hz.inner hv
  have hs : Tendsto (fun n => ⟪y, (q n).fst⟫_ℝ) atTop (𝓝 ⟪y, u⟫_ℝ) :=
    hy.inner hu
  have ht0 : Tendsto (fun n => ⟪z, (q n).snd⟫_ℝ + ⟪y, (q n).fst⟫_ℝ)
      atTop (𝓝 (0 : ℝ)) := by
    rw [show (fun n => ⟪z, (q n).snd⟫_ℝ + ⟪y, (q n).fst⟫_ℝ) =
      fun _ => 0 from funext he]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (ht.add hs) ht0

-- The two multipliers are applied once to the fixed residual. Thus the
-- passage to the limit uses only convergence of the original two components.
private theorem test_limit
    (raw : Submodule ℝ (GraphPair ν))
    (r : Lp Fiber 2 ν) (hr : ∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0)
    (η h : ℝ → ℝ)
    (hη : MemLp (fun p : ℝ × X => η p.1) ⊤ ν)
    (hh : MemLp (fun p : ℝ × X => h p.1) ⊤ ν)
    (hm : ∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
      q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0)
    (u : Lp Q 2 ν) (v : Lp Fiber 2 ν)
    (q : ℕ → GraphPair ν) (hq : ∀ n, q n ∈ raw)
    (hu : Tendsto (fun n => (q n).fst) atTop (𝓝 u))
    (hv : Tendsto (fun n => (q n).snd) atTop (𝓝 v)) :
    Integrable (fun p => η p.1 * ⟪r p, v p⟫_ℝ) ν ∧
    Integrable (fun p => h p.1 * ⟪r p 0, u p⟫_ℝ) ν ∧
    (∫ p, η p.1 * ⟪r p, v p⟫_ℝ ∂ν) +
      (∫ p, h p.1 * ⟪r p 0, u p⟫_ℝ ∂ν) = 0 := by
  obtain ⟨z, hz⟩ := weighted_vector η hη r
  obtain ⟨y, hy⟩ := weighted_coordinate h hh r
  have he (n : ℕ) : ⟪z, (q n).snd⟫_ℝ + ⟪y, (q n).fst⟫_ℝ = 0 :=
    raw_identity raw r hr η h hm z hz y hy (q n) (hq n)
  obtain ⟨iv, ev⟩ := weighted_pairing z η (⇑r) hz v
  obtain ⟨iu, eu⟩ := weighted_pairing y h (fun p => r p 0) hy u
  refine ⟨iv, iu, ?_⟩
  rw [ev, eu]
  exact limit_identity z y u v q hu hv he

end RawTests

theorem one_closed_slab_projection_tests_its_own_temporal_multiplier :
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
    ∀ η h : ℝ → ℝ, Continuous η → Continuous h →
      (∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
        q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0) →
      ∀ f : Y,
        let u := J (S f)
        let v := D (S f)
        let r := f - v
        ‖r‖ ≤ ‖f‖ ∧ ‖u‖ ≤ (b - a) * ‖f‖ ∧
        Integrable (fun p => η p.1 * ⟪r p, v p⟫_ℝ) ν ∧
        Integrable (fun p => h p.1 * ⟪r p 0, u p⟫_ℝ) ν ∧
        (∫ p, η p.1 * ⟪r p, v p⟫_ℝ ∂ν) +
          (∫ p, h p.1 * ⟪r p 0, u p⟫_ℝ ∂ν) = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D S hS
    η h hη hh hm f u v r
  obtain ⟨T, _, unique, _, estimates, _⟩ :=
    one_corrected_slab_pair_satisfies_every_first_and_adjoint_quaternion_test
      X μ a b B A hab hBA raw hraw
  have eST : S = T := unique S hS
  subst T
  obtain ⟨hr, _, _, _, _, hres, _, hval, _, _, _, _, q, hq, hu, hv, _, _⟩ :=
    estimates (0 : H) f
  refine ⟨hres, hval, ?_⟩
  exact test_limit raw r hr η h
    (compact_weight μ a b η hη) (compact_weight μ a b h hh)
    hm u v q hq hu hv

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
    ∀ η h : ℝ → ℝ, Continuous η → Continuous h →
      (∀ q ∈ raw, ∃ q' ∈ raw, ∀ᵐ p ∂ν, ∀ i : Fin 4,
        q'.snd p i = η p.1 • q.snd p i + if i = 0 then h p.1 • q.fst p else 0) →
      ∀ f : Y,
        let u := J (S f)
        let v := D (S f)
        let r := f - v
        ‖r‖ ≤ ‖f‖ ∧ ‖u‖ ≤ (b - a) * ‖f‖ ∧
        Integrable (fun p => η p.1 * ⟪r p, v p⟫_ℝ) ν ∧
        Integrable (fun p => h p.1 * ⟪r p 0, u p⟫_ℝ) ν ∧
        (∫ p, η p.1 * ⟪r p, v p⟫_ℝ ∂ν) +
          (∫ p, h p.1 * ⟪r p 0, u p⟫_ℝ ∂ν) = 0 := one_closed_slab_projection_tests_its_own_temporal_multiplier.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneClosedSlabProjectionTestsItsOwnTemporalMultiplier
