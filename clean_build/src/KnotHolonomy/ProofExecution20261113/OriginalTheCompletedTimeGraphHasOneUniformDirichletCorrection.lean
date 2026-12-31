import KnotHolonomy.ProofExecution20261113.OriginalTheMidpointIdentityGivesTheUniformCovariantTimePoincareBound
import KnotHolonomy.ProofExecution20261113.OriginalTheDirichletCorrectionLeavesOnlyItsSmallOrthogonalCovariantResidual
import Mathlib.Topology.Sequences

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
open Filter MeasureTheory Set
open scoped _root_.Topology InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalTheMidpointIdentityGivesTheUniformCovariantTimePoincareBound
open OriginalTheDirichletCorrectionLeavesOnlyItsSmallOrthogonalCovariantResidual

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompletedTimeGraphHasOneUniformDirichletCorrection

universe u v w

private theorem completed_time_bound
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (V Y : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (a b : ℝ)
    (J : V →L[ℝ] Lp E 2 ((volume.restrict (Icc a b)).prod μ))
    (D : V →L[ℝ] Y) (s : Set V)
    (hab : a < b) (hs : Dense s)
    (htest : (∀ x ∈ s, ∃ d : Lp E 2 ((volume.restrict (Icc a b)).prod μ),
      ‖d‖ ≤ ‖D x‖ ∧
      (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => J x (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t))) :
    ∀ x, ‖J x‖ ≤ (b - a) * ‖D x‖ := by
  have hrow := (the_midpoint_identity_gives_the_uniform_covariant_time_poincare_bound.{u,v}
    E X μ a b hab).2.1
  have hcore (x : V) (hx : x ∈ s) : ‖J x‖ ≤ (b - a) * ‖D x‖ := by
    obtain ⟨d, hd, hrep⟩ := htest x hx
    exact ((hrow (J x) d hrep).2).trans
      (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hab.le))
  have hclosed : IsClosed {x : V | ‖J x‖ ≤ (b - a) * ‖D x‖} :=
    isClosed_le J.continuous.norm (continuous_const.mul D.continuous.norm)
  exact hs.induction (P := fun x => ‖J x‖ ≤ (b - a) * ‖D x‖) hcore hclosed

section

variable {V Y : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem closed_differential_image
    (D : V →L[ℝ] Y) (S : Y →L[ℝ] V)
    (hleft : S.comp D = ContinuousLinearMap.id ℝ V) :
    IsClosed (Set.range D) := by
  have hfix : Set.range D = {y : Y | D (S y) = y} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : S (D x) = x :=
        congrArg (fun L : V →L[ℝ] V => L x) hleft
      exact congrArg D hx
    · intro hy
      exact ⟨S y, hy⟩
  rw [hfix]
  exact isClosed_eq (D.continuous.comp S.continuous) continuous_id

private theorem dense_differential_image
    (D : V →L[ℝ] Y) (s : Set V) (hs : Dense s)
    (hclosed : IsClosed (Set.range D)) :
    closure (D '' s) = Set.range D := by
  apply Set.Subset.antisymm
  · apply hclosed.closure_subset_iff.mpr
    rintro y ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro y ⟨x, rfl⟩
    have hmem (z : V) (hz : z ∈ s) : D z ∈ closure (D '' s) :=
      subset_closure ⟨z, hz, rfl⟩
    exact hs.induction (P := fun z => D z ∈ closure (D '' s))
      hmem (isClosed_closure.preimage D.continuous) x

private theorem tests_detect_orthogonality
    (D : V →L[ℝ] Y) (s : Set V) (hs : Dense s)
    (r : Y) :
    (∀ y ∈ s, ⟪r, D y⟫_ℝ = 0) ↔ ∀ y, ⟪r, D y⟫_ℝ = 0 := by
  constructor
  · intro ht
    have hc : Continuous (fun y => ⟪r, D y⟫_ℝ) :=
      continuous_const.inner D.continuous
    exact hs.induction (P := fun y => ⟪r, D y⟫_ℝ = 0)
      ht (isClosed_eq hc continuous_const)
  · exact fun h y _ => h y

private theorem tests_detect_minimum
    (D : V →L[ℝ] Y) (s : Set V) (hs : Dense s)
    (f : Y) (z : V) :
    (∀ y ∈ s, ‖f - D z‖ ≤ ‖f - D y‖) ↔ ∀ y, ‖f - D z‖ ≤ ‖f - D y‖ := by
  constructor
  · intro ht
    have hc : Continuous (fun y => ‖f - D y‖) :=
      (continuous_const.sub D.continuous).norm
    exact hs.induction (P := fun y => ‖f - D z‖ ≤ ‖f - D y‖)
      ht (isClosed_le continuous_const hc)
  · exact fun h y _ => h y

private theorem correction_unique
    (D : V →L[ℝ] Y) (s : Set V)
    (S : Y →L[ℝ] V)
    (hchar : ∀ (f : Y) (z : V), (∀ y ∈ s, ⟪f - D z, D y⟫_ℝ = 0) ↔ z = S f) :
    ∀ R : Y →L[ℝ] V, (∀ f, ∀ y ∈ s, ⟪f - D (R f), D y⟫_ℝ = 0) → R = S := by
  intro R hR
  exact ContinuousLinearMap.ext fun f => (hchar f (R f)).mp (hR f)

private theorem graph_cost
    {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : V →L[ℝ] H) (D : V →L[ℝ] Y) (T C : ℝ)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hshort : ∀ x, ‖J x‖ ≤ T * ‖D x‖)
    (hgraph : ∀ x, ‖x‖ ^ 2 ≤ C * (‖J x‖ ^ 2 + ‖D x‖ ^ 2)) :
    ∀ x, ‖x‖ ^ 2 ≤ C * (1 + T ^ 2) * ‖D x‖ ^ 2 := by
  intro x
  have hs := (sq_le_sq₀ (norm_nonneg (J x))
    (mul_nonneg hT (norm_nonneg (D x)))).mpr (hshort x)
  calc
    _ ≤ C * (‖J x‖ ^ 2 + ‖D x‖ ^ 2) := hgraph x
    _ ≤ C * ((T * ‖D x‖) ^ 2 + ‖D x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) hC
    _ = _ := by ring

private theorem trial_error
    (D : V →L[ℝ] Y) (B : ℝ)
    (hcost : ∀ x, ‖x‖ ^ 2 ≤ B * ‖D x‖ ^ 2)
    (f : Y) (x : V)
    (hgap : ∀ z, ‖f - D z‖ ^ 2 = ‖f - D x‖ ^ 2 + ‖D (x - z)‖ ^ 2) :
    ∀ z, ‖z - x‖ ^ 2 ≤ B * (‖f - D z‖ ^ 2 - ‖f - D x‖ ^ 2) := by
  intro z
  rw [norm_sub_rev z x, hgap z, add_sub_cancel_left]
  exact hcost (x - z)

private theorem minimizing_sequence
    (D : V →L[ℝ] Y) (B : ℝ)
    (f : Y) (x : V)
    (htrial : ∀ z, ‖z - x‖ ^ 2 ≤ B * (‖f - D z‖ ^ 2 - ‖f - D x‖ ^ 2))
    (z : ℕ → V) :
    Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖f - D x‖ ^ 2)) ↔
      Tendsto z atTop (𝓝 x) := by
  constructor
  · intro hmin
    have hgap : Tendsto (fun n => B * (‖f - D (z n)‖ ^ 2 - ‖f - D x‖ ^ 2))
        atTop (𝓝 0) := by
      have hzero (c : ℝ) : B * (c - c) = 0 := by rw [sub_self, mul_zero]
      rw [← hzero (‖f - D x‖ ^ 2)]
      exact (hmin.sub_const (‖f - D x‖ ^ 2)).const_mul B
    have hs : Tendsto (fun n => ‖z n - x‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n => htrial (z n)) hgap
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, dist_eq_norm] using hs.sqrt
  · intro hz
    exact ((tendsto_const_nhds.sub
      ((D.continuous.tendsto x).comp hz)).norm).pow 2

private theorem approximating_tests
    (D : V →L[ℝ] Y) (s : Set V) (hs : Dense s)
    (f : Y) (x : V) :
    ∃ z : ℕ → V, (∀ n, z n ∈ s) ∧ Tendsto z atTop (𝓝 x) ∧
      Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖f - D x‖ ^ 2)) := by
  obtain ⟨z, hmem, hz⟩ := mem_closure_iff_seq_limit.mp (hs x)
  refine ⟨z, hmem, hz, ?_⟩
  exact ((tendsto_const_nhds.sub ((D.continuous.tendsto x).comp hz)).norm).pow 2

end

theorem the_completed_time_graph_has_one_uniform_dirichlet_correction :
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (V Y : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (a b C : ℝ)
    (J : V →L[ℝ] Lp E 2 ((volume.restrict (Icc a b)).prod μ))
    (D : V →L[ℝ] Y) (s : Set V),
    a < b → 0 < C → Dense s →
    (∀ x, ‖x‖ ^ 2 ≤ C * (‖J x‖ ^ 2 + ‖D x‖ ^ 2)) →
    (∀ x ∈ s, ∃ d : Lp E 2 ((volume.restrict (Icc a b)).prod μ),
      ‖d‖ ≤ ‖D x‖ ∧
      (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => J x (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t)) →
    (∀ x, ‖J x‖ ≤ (b - a) * ‖D x‖) ∧
    (∀ x, ‖x‖ ^ 2 ≤ C * (1 + (b - a) ^ 2) * ‖D x‖ ^ 2) ∧
    IsClosed (Set.range D) ∧ closure (D '' s) = Set.range D ∧
    ∃ S : Y →L[ℝ] V,
      let P := D.comp S
      let A := ContinuousLinearMap.id ℝ Y - P
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      P.comp P = P ∧ A.comp A = A ∧
      P.comp A = 0 ∧ A.comp P = 0 ∧
      ‖P‖ ≤ 1 ∧ ‖A‖ ≤ 1 ∧ ‖J.comp S‖ ≤ b - a ∧
      (∀ f g, ⟪A f, P g⟫_ℝ = 0) ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ y ∈ s, ⟪f - D (R f), D y⟫_ℝ = 0) → R = S) ∧
      ∀ f : Y,
        let x := S f
        let r := f - D x
        (∀ y, ⟪r, D y⟫_ℝ = 0) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧ ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ C * (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        (∀ z, ‖f - D z‖ ^ 2 = ‖r‖ ^ 2 + ‖D (x - z)‖ ^ 2) ∧
        (∀ z, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        (∀ z, (∀ y ∈ s, ‖f - D z‖ ≤ ‖f - D y‖) ↔ z = x) ∧
        (∀ z, (∀ y ∈ s, ⟪f - D z, D y⟫_ℝ = 0) ↔ z = x) ∧
        (∀ z, ‖z - x‖ ^ 2 ≤
          C * (1 + (b - a) ^ 2) * (‖f - D z‖ ^ 2 - ‖r‖ ^ 2)) ∧
        (∀ z : ℕ → V,
          Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖r‖ ^ 2)) ↔
            Tendsto z atTop (𝓝 x)) ∧
        ∃ z : ℕ → V, (∀ n, z n ∈ s) ∧ Tendsto z atTop (𝓝 x) ∧
          Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖r‖ ^ 2)) := by
  intro E _ _ X _ μ _ V Y _ _ _ _ _ a b C J D s hab hC hs hgraph htest
  have hT : 0 < b - a := sub_pos.mpr hab
  have hshort := completed_time_bound E X μ V Y a b J D s hab hs htest
  have hcost := graph_cost J D (b - a) C hT.le hC.le hshort hgraph
  have hgraph' (x : V) : ‖x‖ ^ 2 ≤ C * (‖D x‖ ^ 2 + ‖J x‖ ^ 2) := by
    rw [add_comm]
    exact hgraph x
  obtain ⟨S, hleft, hPP, hAA, hPA, hAP, hP, hA, hJS, horth, hsol⟩ :=
    the_dirichlet_correction_leaves_only_its_small_orthogonal_covariant_residual.{w,max u v,w}
      V (Lp E 2 ((volume.restrict (Icc a b)).prod μ)) Y J D
      (b - a) C hT hC hshort hgraph'
  have hclosed := closed_differential_image D S hleft
  have hchar (f : Y) (z : V) :
      (∀ y ∈ s, ⟪f - D z, D y⟫_ℝ = 0) ↔ z = S f := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hnormal⟩ := hsol f
    exact (tests_detect_orthogonality D s hs (f - D z)).trans (hnormal z)
  have huniq := correction_unique D s S hchar
  refine ⟨hshort, hcost, hclosed, dense_differential_image D s hs hclosed,
    S, hleft, hPP, hAA, hPA, hAP, hP, hA, hJS, horth, huniq, ?_⟩
  intro f
  obtain ⟨hnormal, henergy, hr, hd, hj, hx, hgap, hbest, heq, hmin, _⟩ := hsol f
  have htrial := trial_error D (C * (1 + (b - a) ^ 2)) hcost f (S f) hgap
  refine ⟨hnormal, henergy, hr, hd, hj, hx, hgap, hbest, heq, ?_, hchar f,
    htrial, minimizing_sequence D _ f (S f) htrial, approximating_tests D s hs f (S f)⟩
  intro z
  exact (tests_detect_minimum D s hs f z).trans (hmin z)

private theorem checkedExpected :
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (V Y : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (a b C : ℝ)
    (J : V →L[ℝ] Lp E 2 ((volume.restrict (Icc a b)).prod μ))
    (D : V →L[ℝ] Y) (s : Set V),
    a < b → 0 < C → Dense s →
    (∀ x, ‖x‖ ^ 2 ≤ C * (‖J x‖ ^ 2 + ‖D x‖ ^ 2)) →
    (∀ x ∈ s, ∃ d : Lp E 2 ((volume.restrict (Icc a b)).prod μ),
      ‖d‖ ≤ ‖D x‖ ∧
      (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => J x (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t)) →
    (∀ x, ‖J x‖ ≤ (b - a) * ‖D x‖) ∧
    (∀ x, ‖x‖ ^ 2 ≤ C * (1 + (b - a) ^ 2) * ‖D x‖ ^ 2) ∧
    IsClosed (Set.range D) ∧ closure (D '' s) = Set.range D ∧
    ∃ S : Y →L[ℝ] V,
      let P := D.comp S
      let A := ContinuousLinearMap.id ℝ Y - P
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      P.comp P = P ∧ A.comp A = A ∧
      P.comp A = 0 ∧ A.comp P = 0 ∧
      ‖P‖ ≤ 1 ∧ ‖A‖ ≤ 1 ∧ ‖J.comp S‖ ≤ b - a ∧
      (∀ f g, ⟪A f, P g⟫_ℝ = 0) ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ y ∈ s, ⟪f - D (R f), D y⟫_ℝ = 0) → R = S) ∧
      ∀ f : Y,
        let x := S f
        let r := f - D x
        (∀ y, ⟪r, D y⟫_ℝ = 0) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧ ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ C * (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        (∀ z, ‖f - D z‖ ^ 2 = ‖r‖ ^ 2 + ‖D (x - z)‖ ^ 2) ∧
        (∀ z, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        (∀ z, (∀ y ∈ s, ‖f - D z‖ ≤ ‖f - D y‖) ↔ z = x) ∧
        (∀ z, (∀ y ∈ s, ⟪f - D z, D y⟫_ℝ = 0) ↔ z = x) ∧
        (∀ z, ‖z - x‖ ^ 2 ≤
          C * (1 + (b - a) ^ 2) * (‖f - D z‖ ^ 2 - ‖r‖ ^ 2)) ∧
        (∀ z : ℕ → V,
          Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖r‖ ^ 2)) ↔
            Tendsto z atTop (𝓝 x)) ∧
        ∃ z : ℕ → V, (∀ n, z n ∈ s) ∧ Tendsto z atTop (𝓝 x) ∧
          Tendsto (fun n => ‖f - D (z n)‖ ^ 2) atTop (𝓝 (‖r‖ ^ 2)) := the_completed_time_graph_has_one_uniform_dirichlet_correction.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheCompletedTimeGraphHasOneUniformDirichletCorrection
