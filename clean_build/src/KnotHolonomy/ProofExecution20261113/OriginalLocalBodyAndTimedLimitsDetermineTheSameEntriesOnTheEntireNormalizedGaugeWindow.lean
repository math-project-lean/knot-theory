import KnotHolonomy.ProofExecution20261113.OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow
import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
open OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open scoped BoundedContinuousFunction
open scoped Classical
set_option maxHeartbeats 315000000
set_option maxRecDepth 76000
set_option synthInstance.maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalBodyAndTimedLimitsDetermineTheSameEntriesOnTheEntireNormalizedGaugeWindow

open Set Filter
open scoped _root_.Topology

private def estimate {F : Type} [NormedAddCommGroup F]
    (U : Set E4) (p L : ℝ) (f : E4 → F) : Prop :=
  (∀ x ∈ U, ‖f x‖ ≤ L) ∧
  ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ L * dist x y ^ p

private theorem signed_estimate {F : Type} [NormedAddCommGroup F]
    {U : Set E4} {p L R : ℝ} {a b f : E4 → F}
    (ha : estimate U p L a) (hb : estimate U p R b)
    (he : EqOn f (fun z => -(a z + b z)) U) :
    estimate U p (L + R) f := by
  constructor
  · intro x hx
    rw [he hx, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (ha.1 x hx) (hb.1 x hx))
  · intro x hx y hy
    have flip (u v : F) : -u - -v = v - u := by
      rw [sub_eq_add_neg, neg_neg, add_comm, sub_eq_add_neg]
    rw [he hx, he hy, flip, add_mul, add_sub_add_comm, dist_comm x y]
    exact (norm_add_le _ _).trans
      (add_le_add (ha.2 y hy x hx) (hb.2 y hy x hx))

private theorem estimate_continuous {U : Set E4} {p L : ℝ} {f : E4 → V}
    (hp : 0 < p) (hf : estimate U p L f) : ContinuousOn f U := by
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : ContinuousAt (fun y => L * dist y x ^ p) x :=
    continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const (.inr hp.le))
  have ht : Tendsto (fun y => L * dist y x ^ p) (𝓝[U] x) (𝓝 0) := by
    simpa only [dist_self, Real.zero_rpow hp.ne', mul_zero] using (hc.continuousWithinAt (s := U)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [dist_eq_norm]
  exact hf.2 y hy x hx

private theorem compact_estimate {F : Type} [NormedAddCommGroup F]
    {Ω : Set E4} {p : ℝ} (hp : 0 < p) (w : ℕ → E4 → F)
    (h : ∀ x ∈ Ω, ∃ (U : Set E4) (L : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < L ∧
      ∀ n, estimate U p L (w n)) :
    SameInteriorHolderBounds Ω p w := by
  intro K hK hsub good
  have cover :=
    local_common_bounds_and_uniform_limits_pass_to_compact_sets_at_every_lower_positive_exponent
      K hK w (fun _ => 0)
  obtain ⟨A, _, allExp⟩ := cover.1 p hp (by
    intro x hx
    obtain ⟨U, L, hU, hxU, hL, hw⟩ := h x (hsub hx)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    refine ⟨r, L, hr, hL, fun n => ⟨fun y hy => (hw n).1 y (hrU hy),
      fun y hy z hz => (hw n).2 y (hrU hy) z (hrU hz)⟩, ?_, ?_⟩
    · intro y _
      simpa using hL.le
    · intro y _ z _
      simpa using mul_nonneg hL.le (Real.rpow_nonneg (dist_nonneg (x := y) (y := z)) p))
  filter_upwards [eventually_ge_atTop A] with L hL
  intro n
  have hn := (allExp p hp le_rfl).1 n
  exact ⟨fun x hx => (hn.1 x hx).trans hL, fun x hx y hy =>
    (hn.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg dist_nonneg _))⟩

private theorem glue {Ω : Set E4} (U : Ω → Set E4)
    (hU : ∀ i, IsOpen (U i)) (hi : ∀ i : Ω, i.val ∈ U i)
    (hs : ∀ i, U i ⊆ Ω) (raw : ℕ → E4 → V) (g : Ω → ℕ → E4 → V)
    (hc : ∀ i n, ContinuousOn (g i n) (U i))
    (ha : ∀ i n, raw n =ᵐ[(volume : Measure E4).restrict (U i)] g i n) :
    ∃ f : ℕ → E4 → V, (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] raw n) ∧
      ∀ i n, EqOn (f n) (g i n) (U i) := by
  let f := fun (n : ℕ) (x : E4) => if hx : x ∈ Ω then g ⟨x, hx⟩ n x else 0
  have agree (i : Ω) (n : ℕ) : EqOn (f n) (g i n) (U i) := by
    intro x hx
    have hxΩ := hs i hx
    let j : Ω := ⟨x, hxΩ⟩
    have hj : raw n =ᵐ[(volume : Measure E4).restrict (U j ∩ U i)] g j n :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (ha j n)
    have hk : raw n =ᵐ[(volume : Measure E4).restrict (U j ∩ U i)] g i n :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (ha i n)
    dsimp only [f]
    rw [dite_eq_left hxΩ]
    exact Measure.eqOn_open_of_ae_eq (hj.symm.trans hk) ((hU j).inter (hU i))
      ((hc j n).mono inter_subset_left) ((hc i n).mono inter_subset_right) ⟨hi j, hx⟩
  refine ⟨f, ?_, agree⟩
  intro n
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have sub : Ω ⊆ ⋃ i ∈ T, U i := by
    rw [hcov]
    exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hi ⟨x, hx⟩⟩
  have hall : f n =ᵐ[(volume : Measure E4).restrict (⋃ i ∈ T, U i)] raw n := by
    apply (ae_eq_restrict_biUnion_iff U hT (f n) (raw n)).mpr
    intro i _
    have he : f n =ᵐ[(volume : Measure E4).restrict (U i)] g i n :=
      ae_restrict_of_forall_mem (hU i).measurableSet (fun _ hx => agree i n hx)
    exact Filter.EventuallyEq.trans he (ha i n).symm
  exact ae_restrict_of_ae_restrict_of_subset sub hall

theorem local_almost_everywhere_sums_of_the_two_controlled_limits_supply_one_representative_and_its_true_interior_derivative :
  ∀ (Ω : Set E4) (p : ℝ) (nextStep : Prop) (raw : ℕ → E4 → V),
    IsOpen Ω → 0 < p →
    let control := fun (W : Set E4) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E4 → V) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ x ∈ Ω, ∃ (U : Set E4) (L L' : ℝ) (a b : ℕ → E4 → V),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ 0 < L ∧ 0 < L' ∧
      (∀ n, control U p nextStep L (a n)) ∧ (∀ n, control U p nextStep L' (b n)) ∧
      (∀ n, raw n =ᵐ[(volume : Measure E4).restrict U] fun z => -(a n z + b n z))) →
    ∃ f : ℕ → E4 → V,
      (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] raw n) ∧
      SameInteriorHolderBounds Ω p f ∧
      (nextStep → (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
        SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n))) := by
  intro Ω p nextStep raw _ hp control h
  choose U L R a b prop using fun i : Ω => h i.val i.property
  have ho (i : Ω) : IsOpen (U i) := (prop i).1
  have hi (i : Ω) : i.val ∈ U i := (prop i).2.1
  have hs (i : Ω) : U i ⊆ Ω := (prop i).2.2.1
  have hL (i : Ω) : 0 < L i + R i :=
    add_pos (prop i).2.2.2.1 (prop i).2.2.2.2.1
  have ha (i : Ω) (n : ℕ) := (prop i).2.2.2.2.2.1 n
  have hb (i : Ω) (n : ℕ) := (prop i).2.2.2.2.2.2.1 n
  let g := fun (i : Ω) (n : ℕ) (z : E4) => -(a i n z + b i n z)
  have patch (i : Ω) (n : ℕ) {v : E4 → V} (he : EqOn v (g i n) (U i)) :
      estimate (U i) p (L i + R i) v :=
    signed_estimate (a := a i n) (b := b i n) (L := L i) (R := R i)
      ⟨(ha i n).1, (ha i n).2.1⟩ ⟨(hb i n).1, (hb i n).2.1⟩ he
  obtain ⟨f, hraw, he⟩ := glue U ho hi hs raw g
    (fun i n => estimate_continuous hp (patch i n (v := g i n) (fun _ _ => rfl)))
    (fun i => (prop i).2.2.2.2.2.2.2)
  refine ⟨f, hraw, compact_estimate hp f ?_, ?_⟩
  · intro x hx
    let i : Ω := ⟨x, hx⟩
    exact ⟨U i, L i + R i, ho i, hi i, hL i, fun n => patch i n (he i n)⟩
  intro step
  have hd (i : Ω) (n : ℕ) (x : E4) (hx : x ∈ U i) :
      HasFDerivAt (f n) (-(fderiv ℝ (a i n) x + fderiv ℝ (b i n) x)) x := by
    have hnear : f n =ᶠ[𝓝 x] g i n := by
      filter_upwards [(ho i).mem_nhds hx] with y hy
      exact he i n hy
    exact (((((ha i n).2.2 step).1 x hx).1.add
      (((hb i n).2.2 step).1 x hx).1).neg).congr_of_eventuallyEq hnear
  refine ⟨fun n x hx => (hd ⟨x, hx⟩ n x (hi ⟨x, hx⟩)).differentiableAt,
    compact_estimate hp (fun n => fderiv ℝ (f n)) ?_⟩
  intro x hx
  let i : Ω := ⟨x, hx⟩
  refine ⟨U i, L i + R i, ho i, hi i, hL i, ?_⟩
  intro n
  have da := (ha i n).2.2 step
  have db := (hb i n).2.2 step
  exact signed_estimate (a := fderiv ℝ (a i n)) (b := fderiv ℝ (b i n))
    (L := L i) (R := R i) ⟨fun y hy => (da.1 y hy).2, da.2⟩
    ⟨fun y hy => (db.1 y hy).2, db.2⟩ (fun y hy => (hd i n y hy).fderiv)

end KnotHolonomy.ProofExecution20261113.OriginalLocalBodyAndTimedLimitsDetermineTheSameEntriesOnTheEntireNormalizedGaugeWindow
