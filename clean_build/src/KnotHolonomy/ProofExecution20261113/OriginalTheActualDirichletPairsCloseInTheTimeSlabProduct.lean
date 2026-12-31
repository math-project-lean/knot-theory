import KnotHolonomy.ProofExecution20261113.OriginalTheCompletedTimeGraphHasOneUniformDirichletCorrection
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
open Filter MeasureTheory Set
open scoped _root_.Topology InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalTheCompletedTimeGraphHasOneUniformDirichletCorrection

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualDirichletPairsCloseInTheTimeSlabProduct

universe u v w

section

variable {H : Type u} {Y : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem dense_raw_pairs (raw : Submodule ℝ (WithLp 2 (H × Y))) :
    Dense {x : raw.topologicalClosure | x.val ∈ raw} := by
  apply Topology.IsInducing.subtypeVal.dense_iff.mpr
  intro x
  have hsub : (raw : Set (WithLp 2 (H × Y))) ⊆
      Subtype.val '' {z : raw.topologicalClosure | z.val ∈ raw} := by
    intro q hq
    exact ⟨⟨q, raw.le_topologicalClosure hq⟩, hq, rfl⟩
  exact closure_mono hsub x.property

private theorem raw_second_image (raw : Submodule ℝ (WithLp 2 (H × Y))) :
    let V := raw.topologicalClosure
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    D '' {x : V | x.val ∈ raw} = WithLp.snd '' (raw : Set (WithLp 2 (H × Y))) := by
  intro V D
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨q, raw.le_topologicalClosure hq⟩, hq, rfl⟩

private theorem orthogonal_on_pairs
    (raw : Submodule ℝ (WithLp 2 (H × Y))) (r : Y) :
    let V := raw.topologicalClosure
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ↔
      ∀ x ∈ {z : V | z.val ∈ raw}, ⟪r, D x⟫_ℝ = 0 := by
  intro V D
  constructor
  · exact fun h x hx => h x.val hx
  · exact fun h q hq => h ⟨q, raw.le_topologicalClosure hq⟩ hq

private theorem pair_sequence
    (raw : Submodule ℝ (WithLp 2 (H × Y))) :
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∀ x : V, ∃ q : ℕ → WithLp 2 (H × Y), (∀ n, q n ∈ raw) ∧
      Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
      Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)) := by
  intro V J D x
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp (dense_raw_pairs raw x)
  exact ⟨fun n => (z n).val, hz, (J.continuous.tendsto x).comp hlim,
    (D.continuous.tendsto x).comp hlim⟩

-- A sequence of physical tests can be checked by its residual cost alone.
private theorem raw_minimizing_sequence
    (raw : Submodule ℝ (WithLp 2 (H × Y))) :
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∀ (f : Y) (x : V),
    (∀ z : ℕ → V,
      Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖f - D x‖ ^ 2)) ↔
        Tendsto z atTop (𝓝 x)) →
    ∀ q : ℕ → WithLp 2 (H × Y), (∀ n, q n ∈ raw) →
      (Tendsto (fun n => ‖f - (q n).snd‖ ^ 2) atTop (𝓝 (‖f - D x‖ ^ 2)) ↔
        Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
        Tendsto (fun n => (q n).snd) atTop (𝓝 (D x))) := by
  intro V J D f x hseq q hq
  let z : ℕ → V := fun n => ⟨q n, raw.le_topologicalClosure (hq n)⟩
  constructor
  · intro hcost
    have hz : Tendsto z atTop (𝓝 x) := (hseq z).mp hcost
    exact ⟨(J.continuous.tendsto x).comp hz, (D.continuous.tendsto x).comp hz⟩
  · rintro ⟨_, hd⟩
    exact ((tendsto_const_nhds.sub hd).norm).pow 2

private theorem raw_uniqueness
    (raw : Submodule ℝ (WithLp 2 (H × Y))) :
    let V := raw.topologicalClosure
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    Function.Injective D → ∀ q ∈ raw, ∀ p ∈ raw, q.snd = p.snd → q = p := by
  intro V D hinj q hq p hp heq
  let x : V := ⟨q, raw.le_topologicalClosure hq⟩
  let y : V := ⟨p, raw.le_topologicalClosure hp⟩
  have hxy : x = y := hinj (show D x = D y from heq)
  exact congrArg Subtype.val hxy

end

-- The parent quantifies its domain and target in one universe.
-- Use the same norm and inner product on the lifted target.
@[instance_reducible] private def liftedInner (Y : Type w) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    InnerProductSpace ℝ (ULift.{u} Y) where
  inner x y := ⟪x.down, y.down⟫_ℝ
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

private theorem solve_on_the_graph
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (V : Type (max u v w)) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (Y : Type w) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (a b : ℝ)
    (J : V →L[ℝ] Lp E 2 ((volume.restrict (Icc a b)).prod μ))
    (D : V →L[ℝ] Y) (s : Set V)
    (hab : a < b) (hs : Dense s)
    (hnorm : ∀ x, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖D x‖ ^ 2)
    (htest : ∀ x ∈ s, ∃ d : Lp E 2 ((volume.restrict (Icc a b)).prod μ),
      ‖d‖ ≤ ‖D x‖ ∧
      (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => J x (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t)) :
    (∀ x, ‖J x‖ ≤ (b - a) * ‖D x‖) ∧
    (∀ x, ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖D x‖ ^ 2) ∧
    Function.Injective D ∧ IsClosed (Set.range D) ∧ closure (D '' s) = Set.range D ∧
    ∀ f : Y, ∃ x : V,
      let r := f - D x
      (∀ y, ⟪r, D y⟫_ℝ = 0) ∧
      ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
      ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧ ‖J x‖ ≤ (b - a) * ‖f‖ ∧
      ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
      (∀ z, ‖f - D z‖ ^ 2 = ‖r‖ ^ 2 + ‖D (x - z)‖ ^ 2) ∧
      (∀ z, ‖r‖ ≤ ‖f - D z‖) ∧
      (∀ z, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
      (∀ z, (∀ y ∈ s, ⟪f - D z, D y⟫_ℝ = 0) ↔ z = x) ∧
      (∀ z, ‖z - x‖ ^ 2 ≤
        (1 + (b - a) ^ 2) * (‖f - D z‖ ^ 2 - ‖r‖ ^ 2)) ∧
      (∀ z : ℕ → V,
        Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖r‖ ^ 2)) ↔
          Tendsto z atTop (𝓝 x)) := by
  let instLift : InnerProductSpace ℝ (ULift.{max u v} Y) := liftedInner Y
  let e : ULift.{max u v} Y ≃L[ℝ] Y := ContinuousLinearEquiv.ulift
  let D' := e.symm.toContinuousLinearMap.comp D
  have hgraph (x : V) : ‖x‖ ^ 2 ≤ 1 * (‖J x‖ ^ 2 + ‖D' x‖ ^ 2) := by
    rw [one_mul]
    exact (hnorm x).le
  obtain ⟨hJ, hcost, hc, _, S, hleft, _, _, _, _, _, _, _, _, _, hsol⟩ :=
    the_completed_time_graph_has_one_uniform_dirichlet_correction.{u,v,max u v w}
      E X μ V (ULift.{max u v} Y) a b 1 J D' s hab zero_lt_one hs hgraph htest
  have hret (x : V) : S (D' x) = x :=
    congrArg (fun A : V →L[ℝ] V => A x) hleft
  have hinj : Function.Injective D := by
    intro x y h
    have h' : D' x = D' y := congrArg e.symm h
    exact (hret x).symm.trans ((congrArg S h').trans (hret y))
  have hrange : Set.range D = e.symm ⁻¹' Set.range D' := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, e.symm.injective hz⟩
  have hclosed : IsClosed (Set.range D) := by
    rw [hrange]
    exact hc.preimage e.symm.continuous
  have hdense : closure (D '' s) = Set.range D := by
    apply Set.Subset.antisymm
    · apply hclosed.closure_subset_iff.mpr
      rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have hmem (z : V) (hz : z ∈ s) : D z ∈ closure (D '' s) :=
        subset_closure ⟨z, hz, rfl⟩
      exact hs.induction (P := fun z => D z ∈ closure (D '' s))
        hmem (isClosed_closure.preimage D.continuous) x
  refine ⟨hJ, ?_, hinj, hclosed, hdense, ?_⟩
  · intro x
    simpa only [one_mul] using
      (show ‖x‖ ^ 2 ≤ 1 * (1 + (b - a) ^ 2) * ‖D x‖ ^ 2 from hcost x)
  intro f
  obtain ⟨ho, he, hr, hd, hj, hx, hgap, hbest, heq, _, hchar, htrial, hseq, _⟩ :=
    hsol (e.symm f)
  refine ⟨S (e.symm f), ho, he, hr, hd, hj, ?_, hgap, hbest, heq, hchar, ?_, hseq⟩
  · rw [one_mul] at hx
    exact hx
  · intro z
    have h := htrial z
    rw [one_mul] at h
    exact h

section

variable {V : Type u} {Y : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem unique_minimizer
    (D : V →L[ℝ] Y) (f : Y) (x : V)
    (hmin : ∀ z, ‖f - D x‖ ≤ ‖f - D z‖)
    (heq : ∀ z, ‖f - D z‖ = ‖f - D x‖ ↔ z = x) :
    ∃! z, ∀ y, ‖f - D z‖ ≤ ‖f - D y‖ := by
  refine ⟨x, hmin, ?_⟩
  intro z hz
  exact (heq z).mp (le_antisymm (hz x) (hmin z))

private theorem compare_trials
    (D : V →L[ℝ] Y) (f : Y) (x : V) (B : ℝ)
    (htrial : ∀ z, ‖z - x‖ ^ 2 ≤ B * (‖f - D z‖ ^ 2 - ‖f - D x‖ ^ 2))
    (z : V) (ε : ℝ) (hB : 0 ≤ B)
    (hz : ‖f - D z‖ ^ 2 ≤ ‖f - D x‖ ^ 2 + ε) :
    ‖z - x‖ ^ 2 ≤ B * ε := by
  apply (htrial z).trans
  apply mul_le_mul_of_nonneg_left _ hB
  exact sub_le_iff_le_add.mpr (hz.trans_eq (add_comm _ ε))

end

theorem the_actual_dirichlet_pairs_close_in_the_time_slab_product :
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (Y : Type w) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (a b : ℝ),
    let H := Lp E 2 ((volume.restrict (Icc a b)).prod μ)
    let W := WithLp 2 (H × Y)
    ∀ raw : Submodule ℝ W, a < b →
    (∀ q ∈ raw, ∃ d : H, ‖d‖ ≤ ‖q.snd‖ ∧
      (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => q.fst (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t)) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    let s := {x : V | x.val ∈ raw}
    Dense s ∧
    (∀ x : V, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖D x‖ ^ 2) ∧
    (∀ x : V, ‖J x‖ ≤ (b - a) * ‖D x‖) ∧
    (∀ x : V, ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖D x‖ ^ 2) ∧
    Function.Injective D ∧ IsClosed (Set.range D) ∧
    (∀ q ∈ raw, ∀ p ∈ raw, q.snd = p.snd → q = p) ∧
    closure (WithLp.snd '' (raw : Set W)) = Set.range D ∧
    ∀ f : Y,
      (∃! x : V, ∀ z : V, ‖f - D x‖ ≤ ‖f - D z‖) ∧
      ∃ x : V,
        let r := f - D x
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        (∀ z : V, (∀ q ∈ raw, ⟪f - D z, q.snd⟫_ℝ = 0) ↔ z = x) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧ ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        (∀ z : V, ‖f - D z‖ ^ 2 = ‖r‖ ^ 2 + ‖D (x - z)‖ ^ 2) ∧
        (∀ z : V, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z : V, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        (∀ (z : V) (ε : ℝ), ‖f - D z‖ ^ 2 ≤ ‖r‖ ^ 2 + ε →
          ‖z - x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ε) ∧
        (∀ z : ℕ → V,
          Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖r‖ ^ 2)) ↔
            Tendsto z atTop (𝓝 x)) ∧
        (∀ q : ℕ → W, (∀ n, q n ∈ raw) →
          (Tendsto (fun n => ‖f - (q n).snd‖ ^ 2) atTop (𝓝 (‖r‖ ^ 2)) ↔
            Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
            Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)))) ∧
        ∃ q : ℕ → W, (∀ n, q n ∈ raw) ∧
          Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
          Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)) := by
  intro E _ _ _ X _ μ _ Y _ _ _ a b H W raw hab hraw V J D s
  have hs : Dense s := dense_raw_pairs raw
  have hnorm (x : V) : ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖D x‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 x.val
  have htest (x : V) (hx : x ∈ s) :
      ∃ d : H, ‖d‖ ≤ ‖D x‖ ∧
        (∀ᵐ y ∂μ, ∃ U : ℝ → E,
          U =ᵐ[volume.restrict (Icc a b)] (fun t => J x (t, y)) ∧
          U a = 0 ∧ U b = 0 ∧
          AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t) :=
    hraw x.val hx
  obtain ⟨hJ, hcost, hinj, hclosed, him, hsol⟩ :=
    solve_on_the_graph E X μ V Y a b J D s hab hs hnorm htest
  have hrawImage : closure (WithLp.snd '' (raw : Set W)) = Set.range D :=
    (congrArg closure (raw_second_image raw)).symm.trans him
  refine ⟨hs, hnorm, hJ, hcost, hinj, hclosed, raw_uniqueness raw hinj, hrawImage, ?_⟩
  intro f
  obtain ⟨x, ho, he, hr, hd, hj, hx, hgap, hmin, heq, hchar, htrial, hseq⟩ := hsol f
  have hnormal : ∀ q ∈ raw, ⟪f - D x, q.snd⟫_ℝ = 0 :=
    (orthogonal_on_pairs raw (f - D x)).mpr (fun y _ => ho y)
  have hcharacter (z : V) :
      (∀ q ∈ raw, ⟪f - D z, q.snd⟫_ℝ = 0) ↔ z = x :=
    (orthogonal_on_pairs raw (f - D z)).trans (hchar z)
  refine ⟨unique_minimizer D f x hmin heq, x, hnormal, hcharacter, he, hr, hd, hj,
    hx, hgap, hmin, heq, ?_, hseq, raw_minimizing_sequence raw f x hseq,
    pair_sequence raw x⟩
  intro z ε hz
  exact compare_trials D f x _ htrial z ε
    (add_nonneg zero_le_one (sq_nonneg _)) hz

private theorem checkedExpected :
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (Y : Type w) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (a b : ℝ),
    let H := Lp E 2 ((volume.restrict (Icc a b)).prod μ)
    let W := WithLp 2 (H × Y)
    ∀ raw : Submodule ℝ W, a < b →
    (∀ q ∈ raw, ∃ d : H, ‖d‖ ≤ ‖q.snd‖ ∧
      (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => q.fst (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t)) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    let s := {x : V | x.val ∈ raw}
    Dense s ∧
    (∀ x : V, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖D x‖ ^ 2) ∧
    (∀ x : V, ‖J x‖ ≤ (b - a) * ‖D x‖) ∧
    (∀ x : V, ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖D x‖ ^ 2) ∧
    Function.Injective D ∧ IsClosed (Set.range D) ∧
    (∀ q ∈ raw, ∀ p ∈ raw, q.snd = p.snd → q = p) ∧
    closure (WithLp.snd '' (raw : Set W)) = Set.range D ∧
    ∀ f : Y,
      (∃! x : V, ∀ z : V, ‖f - D x‖ ≤ ‖f - D z‖) ∧
      ∃ x : V,
        let r := f - D x
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        (∀ z : V, (∀ q ∈ raw, ⟪f - D z, q.snd⟫_ℝ = 0) ↔ z = x) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧ ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        (∀ z : V, ‖f - D z‖ ^ 2 = ‖r‖ ^ 2 + ‖D (x - z)‖ ^ 2) ∧
        (∀ z : V, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z : V, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        (∀ (z : V) (ε : ℝ), ‖f - D z‖ ^ 2 ≤ ‖r‖ ^ 2 + ε →
          ‖z - x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ε) ∧
        (∀ z : ℕ → V,
          Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖r‖ ^ 2)) ↔
            Tendsto z atTop (𝓝 x)) ∧
        (∀ q : ℕ → W, (∀ n, q n ∈ raw) →
          (Tendsto (fun n => ‖f - (q n).snd‖ ^ 2) atTop (𝓝 (‖r‖ ^ 2)) ↔
            Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
            Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)))) ∧
        ∃ q : ℕ → W, (∀ n, q n ∈ raw) ∧
          Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
          Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)) := the_actual_dirichlet_pairs_close_in_the_time_slab_product.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualDirichletPairsCloseInTheTimeSlabProduct
