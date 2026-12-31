import KnotHolonomy.ProofExecution20261113.OriginalTheActualDirichletPairsCloseInTheTimeSlabProduct
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
open Filter MeasureTheory Set
open scoped _root_.Topology InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalTheActualDirichletPairsCloseInTheTimeSlabProduct

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWholeTimeSlabAdmitsOneLinearWeakGaugeCorrection

universe u v w

section

variable {V : Type u} {Y : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem linear_selection
    (D : V →L[ℝ] Y) (A : Set Y) (F : Y → V) (B : ℝ)
    (hB : 0 ≤ B)
    (hchar : ∀ f z, (∀ y ∈ A, ⟪f - D z, y⟫_ℝ = 0) ↔ z = F f)
    (hcost : ∀ f, ‖F f‖ ^ 2 ≤ B * ‖f‖ ^ 2) :
    ∃ S : Y →L[ℝ] V, ∀ f, S f = F f := by
  have ho (f : Y) := (hchar f (F f)).mpr rfl
  have hadd (f g : Y) : F (f + g) = F f + F g := by
    symm
    apply (hchar _ _).mp
    intro y hy
    rw [map_add, show f + g - (D (F f) + D (F g)) =
      (f - D (F f)) + (g - D (F g)) by abel, inner_add_left,
      ho f y hy, ho g y hy, add_zero]
  have hsmul (c : ℝ) (f : Y) : F (c • f) = c • F f := by
    symm
    apply (hchar _ _).mp
    intro y hy
    rw [map_smul, ← smul_sub, real_inner_smul_left, ho f y hy, mul_zero]
  let A₀ : Y →ₗ[ℝ] V :=
    { toFun := F
      map_add' := hadd
      map_smul' := hsmul }
  have hb (f : Y) : ‖A₀ f‖ ≤ Real.sqrt B * ‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg f))).mp
    rw [mul_pow, Real.sq_sqrt hB]
    exact hcost f
  exact ⟨A₀.mkContinuous (Real.sqrt B) hb, fun _ => rfl⟩

end

section

variable {H : Type u} {Y : Type w} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem weak_identity
    (raw : Submodule ℝ (WithLp 2 (H × Y))) (g u : H) (f d : Y)
    (q : ℕ → WithLp 2 (H × Y)) (hq : ∀ n, q n ∈ raw)
    (hu : Tendsto (fun n => (q n).fst) atTop (𝓝 u))
    (hd : Tendsto (fun n => (q n).snd) atTop (𝓝 d))
    (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ)
    (htest : ∀ p ∈ raw, L p.fst = T p.snd)
    (hdata : L g = T f) :
    L (g - u) = T (f - d) := by
  have heq : (fun n => L (q n).fst) = fun n => T (q n).snd :=
    funext fun n => htest (q n) (hq n)
  have hl : Tendsto (fun n => L (q n).fst) atTop (𝓝 (L u)) :=
    (L.continuous.tendsto u).comp hu
  rw [heq] at hl
  have hlim : L u = T d := tendsto_nhds_unique hl ((T.continuous.tendsto d).comp hd)
  rw [map_sub, map_sub, hdata, hlim]

private theorem difference_bound
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] H) (D : V →L[ℝ] Y) (S : Y →L[ℝ] V) (τ : ℝ)
    (hcost : ∀ f, ‖S f‖ ^ 2 ≤ (1 + τ ^ 2) * ‖f‖ ^ 2)
    (hJ : ∀ f, ‖J (S f)‖ ≤ τ * ‖f‖)
    (hr : ∀ f, ‖f - D (S f)‖ ≤ ‖f‖)
    (he : ∀ f, ‖f‖ ^ 2 = ‖f - D (S f)‖ ^ 2 + ‖D (S f)‖ ^ 2)
    (g g' : H) (f f' : Y) :
    let w := g - J (S f)
    let w' := g' - J (S f')
    let r := f - D (S f)
    let r' := f' - D (S f')
    S f - S f' = S (f - f') ∧
    w - w' = (g - g') - J (S (f - f')) ∧
    r - r' = (f - f') - D (S (f - f')) ∧
    ‖S f - S f'‖ ^ 2 ≤ (1 + τ ^ 2) * ‖f - f'‖ ^ 2 ∧
    ‖(w - w') - (g - g')‖ ≤ τ * ‖f - f'‖ ∧
    ‖w - w'‖ ≤ ‖g - g'‖ + τ * ‖f - f'‖ ∧
    ‖r - r'‖ ≤ ‖f - f'‖ ∧
    ‖f - f'‖ ^ 2 = ‖r - r'‖ ^ 2 + ‖D (S f) - D (S f')‖ ^ 2 := by
  intro w w' r r'
  have hw : w - w' = (g - g') - J (S (f - f')) := by
    dsimp only [w, w']
    rw [map_sub, map_sub]
    abel
  have hres : r - r' = (f - f') - D (S (f - f')) := by
    dsimp only [r, r']
    rw [map_sub, map_sub]
    abel
  refine ⟨(map_sub S f f').symm, hw, hres, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_sub]
    exact hcost _
  · rw [hw, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hJ _
  · rw [hw]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hJ _))
  · rw [hres]
    exact hr _
  · rw [hres, ← map_sub D, ← map_sub S]
    exact he _

end

theorem the_whole_time_slab_admits_one_linear_weak_gauge_correction :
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
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let x := S f
        let w := g - J x
        let r := f - D x
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        (∀ z : V, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z : V, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧
        ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        ‖w - g‖ ≤ (b - a) * ‖f‖ ∧
        ‖w‖ ≤ ‖g‖ + (b - a) * ‖f‖ ∧
        (∀ (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ),
          (∀ q ∈ raw, L q.fst = T q.snd) → L g = T f → L w = T r) ∧
        ∃ q : ℕ → W, (∀ n, q n ∈ raw) ∧
          Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
          Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)) ∧
          Tendsto (fun n => g - (q n).fst) atTop (𝓝 w) ∧
          Tendsto (fun n => f - (q n).snd) atTop (𝓝 r)) ∧
      ∀ (g g' : H) (f f' : Y),
        let w := g - J (S f)
        let w' := g' - J (S f')
        let r := f - D (S f)
        let r' := f' - D (S f')
        S f - S f' = S (f - f') ∧
        w - w' = (g - g') - J (S (f - f')) ∧
        r - r' = (f - f') - D (S (f - f')) ∧
        ‖S f - S f'‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f - f'‖ ^ 2 ∧
        ‖(w - w') - (g - g')‖ ≤ (b - a) * ‖f - f'‖ ∧
        ‖w - w'‖ ≤ ‖g - g'‖ + (b - a) * ‖f - f'‖ ∧
        ‖r - r'‖ ≤ ‖f - f'‖ ∧
        ‖f - f'‖ ^ 2 = ‖r - r'‖ ^ 2 + ‖D (S f) - D (S f')‖ ^ 2 := by
  intro E _ _ _ X _ μ _ Y _ _ _ a b H W raw hab hraw V J D
  obtain ⟨_, _, _, _, _, _, _, _, hmin⟩ :=
    the_actual_dirichlet_pairs_close_in_the_time_slab_product.{u,v,w}
      E X μ Y a b raw hab hraw
  let F : Y → V := fun f => Classical.choose (hmin f).2
  have hF (f : Y) := Classical.choose_spec (hmin f).2
  let A : Set Y := WithLp.snd '' (raw : Set W)
  have hchar (f : Y) (z : V) :
      (∀ y ∈ A, ⟪f - D z, y⟫_ℝ = 0) ↔ z = F f := by
    refine Iff.trans ?_ ((hF f).2.1 z)
    constructor
    · exact fun h q hq => h q.snd ⟨q, hq, rfl⟩
    · rintro h _ ⟨q, hq, rfl⟩
      exact h q hq
  have hcost (f : Y) : ‖F f‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 :=
    (hF f).2.2.2.2.2.2.1
  obtain ⟨S, hS⟩ := linear_selection D A F (1 + (b - a) ^ 2)
    (add_nonneg zero_le_one (sq_nonneg _)) hchar hcost
  have hnormal (f : Y) (z : V) :
      (∀ q ∈ raw, ⟪f - D z, q.snd⟫_ℝ = 0) ↔ z = S f := by
    rw [hS]
    exact (hF f).2.1 z
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change S (D x) = x
    symm
    apply (hnormal (D x) x).mp
    intro q _
    rw [sub_self, inner_zero_left]
  · intro R hR
    exact ContinuousLinearMap.ext fun f => (hnormal f (R f)).mp (hR f)
  · intro g f x w r
    dsimp only [w, r, x]
    rw [hS f]
    obtain ⟨ho, _, he, hr, hd, hj, hx, _, hbest, heq, _, _, _, q, hq, hu, hD⟩ := hF f
    refine ⟨ho, hbest, heq, he, hr, hd, hj, hx, ?_, ?_, ?_, q, hq, hu, hD,
      tendsto_const_nhds.sub hu, tendsto_const_nhds.sub hD⟩
    · rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      exact hj
    · exact (norm_sub_le _ _).trans (add_le_add le_rfl hj)
    · exact weak_identity raw g _ f _ q hq hu hD
  · apply difference_bound J D S (b - a)
    · intro f
      rw [hS]
      exact hcost f
    · intro f
      rw [hS]
      exact (hF f).2.2.2.2.2.1
    · intro f
      rw [hS]
      exact (hF f).2.2.2.1
    · intro f
      rw [hS]
      exact (hF f).2.2.1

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
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let x := S f
        let w := g - J x
        let r := f - D x
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        (∀ z : V, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z : V, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧
        ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        ‖w - g‖ ≤ (b - a) * ‖f‖ ∧
        ‖w‖ ≤ ‖g‖ + (b - a) * ‖f‖ ∧
        (∀ (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ),
          (∀ q ∈ raw, L q.fst = T q.snd) → L g = T f → L w = T r) ∧
        ∃ q : ℕ → W, (∀ n, q n ∈ raw) ∧
          Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
          Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)) ∧
          Tendsto (fun n => g - (q n).fst) atTop (𝓝 w) ∧
          Tendsto (fun n => f - (q n).snd) atTop (𝓝 r)) ∧
      ∀ (g g' : H) (f f' : Y),
        let w := g - J (S f)
        let w' := g' - J (S f')
        let r := f - D (S f)
        let r' := f' - D (S f')
        S f - S f' = S (f - f') ∧
        w - w' = (g - g') - J (S (f - f')) ∧
        r - r' = (f - f') - D (S (f - f')) ∧
        ‖S f - S f'‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f - f'‖ ^ 2 ∧
        ‖(w - w') - (g - g')‖ ≤ (b - a) * ‖f - f'‖ ∧
        ‖w - w'‖ ≤ ‖g - g'‖ + (b - a) * ‖f - f'‖ ∧
        ‖r - r'‖ ≤ ‖f - f'‖ ∧
        ‖f - f'‖ ^ 2 = ‖r - r'‖ ^ 2 + ‖D (S f) - D (S f')‖ ^ 2 := the_whole_time_slab_admits_one_linear_weak_gauge_correction.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheWholeTimeSlabAdmitsOneLinearWeakGaugeCorrection
