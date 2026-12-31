import KnotHolonomy.ProofExecution20261113.OriginalSignedAxialGraphHasItsExactEnergyTail
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
open KnotHolonomy.ProofExecution20261113.OriginalSignedAxialGraphHasItsExactEnergyTail

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothAxialCutPreservesTheFullCrossIntegral

universe u

section Cut

/-- A constant germ supplies both the prescribed value and the derivative
at the outer endpoint, even if the transition law changes further in. -/
private theorem constant_germ {f : ℝ → ℝ} {x c : ℝ}
    (h : ∀ᶠ t in 𝓝 x, f t = c) :
    f x = c ∧ deriv f x = 0 := by
  have hd : HasDerivAt f 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq h
  exact ⟨h.self_of_nhds, hd.deriv⟩

/-- The two internal points ensure that the transition stays constant
on neighborhoods of *both* closed end intervals. No information about
the spaces or the graph enters this choice. -/
private theorem choose_transition (lo hi : ℝ) (hlt : lo < hi) :
    ∃ χ χ' : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
      (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ≤ lo, χ t = 0 ∧ χ' t = 0) ∧
      (∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) := by
  obtain ⟨l, hlo, hl⟩ := exists_between hlt
  obtain ⟨r, hlr, hhi⟩ := exists_between hl
  have hlen : 0 < r - l := sub_pos.mpr hlr
  let z := fun t : ℝ => (t - l) / (r - l)
  let χ := fun t : ℝ => Real.smoothTransition (z t)
  have hz : ContDiff ℝ ∞ z :=
    (contDiff_id.sub contDiff_const).div_const (r - l)
  have hs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hz
  have hd : ∀ t, HasDerivAt χ (deriv χ t) t :=
    fun t => (hs.differentiable (by simp) t).hasDerivAt
  have hc : Continuous (deriv χ) := hs.continuous_deriv (by simp)
  refine ⟨χ, deriv χ, hs, hd, hc, ?_, ?_, ?_⟩
  · intro t
    exact ⟨Real.smoothTransition.nonneg (z t), Real.smoothTransition.le_one (z t)⟩
  · intro t ht
    apply constant_germ
    filter_upwards [gt_mem_nhds (ht.trans_lt hlo)] with s hs'
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hs')) hlen.le)
  · intro t ht
    apply constant_germ
    filter_upwards [lt_mem_nhds (hhi.trans_le ht)] with s hs'
    apply Real.smoothTransition.one_of_one_le
    exact (one_le_div hlen).mpr (sub_le_sub_right (le_of_lt hs') _)

end Cut

section Differential

/-- The boundary weight is one minus the square of the retained
coefficient. Write it as a polynomial without any division by a cutoff. -/
private theorem boundary_regular (χ E : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    {T : ℝ} (hE : AbsolutelyContinuousOnInterval E 1 T) :
    AbsolutelyContinuousOnInterval (fun t => χ t * (2 - χ t) * E t) 1 T := by
  have hw : ContDiff ℝ 1 (fun t => χ t * (2 - χ t)) := by
    have h : ContDiff ℝ 1 χ := hs.of_le (by simp)
    exact h.mul (contDiff_const.sub h)
  exact hw.contDiffOn.absolutelyContinuousOnInterval.fun_mul hE

private theorem boundary_derivative {χ E : ℝ → ℝ} {t d m : ℝ}
    (hd : HasDerivAt χ d t) (hm : HasDerivAt E m t) :
    HasDerivAt (fun s => χ s * (2 - χ s) * E s)
      (χ t * (2 - χ t) * m + 2 * (1 - χ t) * d * E t) t := by
  have h : HasDerivAt (fun s => χ s * (2 - χ s)) (2 * (1 - χ t) * d) t := by
    have eq : 2 * (1 - χ t) * d = d * (2 - χ t) + χ t * (0 - d) := by ring
    rw [eq]
    exact hd.mul ((hasDerivAt_const t (2 : ℝ)).sub hd)
  have eq : χ t * (2 - χ t) * m + 2 * (1 - χ t) * d * E t =
      2 * (1 - χ t) * d * E t + χ t * (2 - χ t) * m := add_comm _ _
  rw [eq]
  exact h.mul hm

/-- At a point of the graph, the defect consists of the lost square
and the mixed term from differentiating the retained primitive.
The latter is expressed using the oriented energy with its original sign. -/
private theorem cross_defect {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v w : H) (x d σ : ℝ) :
    x * (2 - x) * (2 * ‖v‖ ^ 2) + 2 * (1 - x) * d * (σ * inner ℝ w v) =
      2 * ‖v‖ ^ 2 -
      2 * inner ℝ ((1 - x) • v - (σ * d) • w) ((1 - x) • v) := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right]
  ring

/-- A finite cell requires the graph equation only on its restricted
measure. The exact defect is integrable there as an a.e. representative
of the derivative of the absolutely continuous boundary term. -/
private theorem cell_balance (B m f : ℝ → ℝ) {T : ℝ} (hT : 1 ≤ T)
    (hB : AbsolutelyContinuousOnInterval B 1 T) (hbase : B 1 = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc 1 T), HasDerivAt B (m t - f t) t) :
    IntegrableOn (fun t => m t - f t) (Ioc 1 T) Axial ∧
    (∫ t in Ioc 1 T, m t - f t ∂Axial) = B T := by
  have hmeasure : Axial.restrict (Ioc 1 T) = volume.restrict (Ioc 1 T) :=
    Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  have heq : deriv B =ᵐ[volume.restrict (Ioc 1 T)] fun t => m t - f t :=
    hd.mono fun _ h => h.deriv
  have hi : Integrable (deriv B) (volume.restrict (Ioc 1 T)) :=
    hB.intervalIntegrable_deriv.1
  have hftc := hB.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT, hbase, sub_zero] at hftc
  unfold IntegrableOn
  rw [hmeasure]
  exact ⟨hi.congr heq, (integral_congr_ae heq.symm).trans hftc⟩

private theorem cell_cross_balance {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v w : ℝ → H) (σ : ℝ) (E χ χ' : ℝ → ℝ)
    (hs : ContDiff ℝ ∞ χ) (hdχ : ∀ t, HasDerivAt χ (χ' t) t) (hbase : χ 1 = 0)
    (hgraph : ∀ᵐ t ∂Axial, E t = σ * inner ℝ (w t) (v t))
    {T : ℝ} (hT : 1 ≤ T) (hac : AbsolutelyContinuousOnInterval E 1 T)
    (hdE : ∀ᵐ t ∂volume.restrict (Ioc 1 T), HasDerivAt E (2 * ‖v t‖ ^ 2) t) :
    let c := fun t => 1 - χ t
    let old := fun t => 2 * ‖v t‖ ^ 2
    let fresh := fun t => 2 * inner ℝ
      (c t • v t - (σ * χ' t) • w t) (c t • v t)
    IntegrableOn (fun t => old t - fresh t) (Ioc 1 T) Axial ∧
    (∫ t in Ioc 1 T, old t - fresh t ∂Axial) = χ T * (2 - χ T) * E T := by
  intro c old fresh
  let B := fun t => χ t * (2 - χ t) * E t
  have hB : AbsolutelyContinuousOnInterval B 1 T := boundary_regular χ E hs hac
  have hB1 : B 1 = 0 := by simp [B, hbase]
  apply cell_balance B old fresh hT hB hB1
  have hg : ∀ᵐ t ∂volume.restrict (Ioc 1 T), E t = σ * inner ℝ (w t) (v t) :=
    ae_restrict_of_ae_restrict_of_subset (fun _ ht => ht.1) hgraph
  filter_upwards [hdE, hg] with t ht he
  have h := boundary_derivative (hdχ t) ht
  rw [he, cross_defect (v t) (w t) (χ t) (χ' t) σ] at h
  exact h

end Differential


section Tail

/-- Use the finite balance on the one chosen cell. Outside it the
cross integrand is identically zero, so the finite integrability result
extends to the entire axial measure. -/
private theorem extend_cross_integrability (old fresh : ℝ → ℝ) {hi : ℝ}
    (hhi : 1 ≤ hi) (hm : Integrable old Axial)
    (hd : IntegrableOn (fun t => old t - fresh t) (Ioc 1 hi) Axial)
    (hz : ∀ t ≥ hi, fresh t = 0) :
    Integrable fresh Axial := by
  have hfront : IntegrableOn fresh (Ioc 1 hi) Axial := by
    have haux : IntegrableOn old (Ioc 1 hi) Axial := hm.integrableOn
    have hsub : IntegrableOn (fun t => old t - (old t - fresh t)) (Ioc 1 hi) Axial :=
      haux.sub hd
    simpa only [sub_sub_cancel] using hsub
  have hback : IntegrableOn fresh (Ioi hi) volume := by
    have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi hi) volume :=
      (integrable_zero _ _ _).integrableOn
    exact hzero.congr_fun (fun t ht => (hz t (le_of_lt ht)).symm) measurableSet_Ioi
  have hmeasure : Axial.restrict (Ioc 1 hi) = volume.restrict (Ioc 1 hi) :=
    Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  unfold IntegrableOn at hfront
  rw [hmeasure] at hfront
  change IntegrableOn fresh (Ioi 1) volume
  rw [← Ioc_union_Ioi_eq_Ioi hhi]
  exact IntegrableOn.union hfront hback

/-- Keep the measure of the front cell in the same form as the defect
identity, and use ordinary volume on the remaining open tail. -/
private theorem split_at_cell (m : ℝ → ℝ) (hm : Integrable m Axial)
    (T : ℝ) (hT : 1 ≤ T) :
    (∫ t in Ioc 1 T, m t ∂Axial) + (∫ t in Ioi T, m t) = ∫ t, m t ∂Axial := by
  have hi : IntegrableOn m (Ioi 1) volume := hm
  have split := intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi hT))
  have hmeasure : Axial.restrict (Ioc 1 T) = volume.restrict (Ioc 1 T) :=
    Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  rw [intervalIntegral.integral_of_le hT, ← hmeasure] at split
  exact split

/-- The boundary coefficient is exactly one once the transition has
ended. Thus even the finite integral up to the first such point already
contains the entire old mass. -/
private theorem exact_after_cut (old fresh E χ : ℝ → ℝ) {hi : ℝ}
    (hhi : 1 ≤ hi) (hone : ∀ t ≥ hi, χ t = 1)
    (hm : Integrable old Axial) (hf : Integrable fresh Axial)
    (htail : ∀ T ≥ (1 : ℝ), E T = -(∫ t in Ioi T, old t))
    (hbalance : ∀ T ≥ (1 : ℝ), (∫ t in Ioc 1 T, old t - fresh t ∂Axial) =
      χ T * (2 - χ T) * E T) :
    ∀ T ≥ hi, (∫ t in Ioc 1 T, fresh t ∂Axial) = ∫ t, old t ∂Axial := by
  intro T hT
  have ht := hhi.trans hT
  have hfront : Integrable old (Axial.restrict (Ioc 1 T)) := hm.integrableOn
  have hcross : Integrable fresh (Axial.restrict (Ioc 1 T)) := hf.integrableOn
  have h := hbalance T ht
  rw [integral_sub hfront hcross, hone T hT, htail T ht] at h
  have hsplit := split_at_cell old hm T ht
  linarith only [h, hsplit]

private theorem full_cross_integral (old fresh : ℝ → ℝ) {hi : ℝ}
    (hhi : 1 ≤ hi) (hf : Integrable fresh Axial)
    (hz : ∀ t ≥ hi, fresh t = 0)
    (heq : (∫ t in Ioc 1 hi, fresh t ∂Axial) = ∫ t, old t ∂Axial) :
    (∫ t, fresh t ∂Axial) = ∫ t, old t ∂Axial := by
  have hempty : (∫ t in Ioi hi, fresh t) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => hz t (le_of_lt ht)
  rw [← split_at_cell fresh hf hi hhi, hempty, add_zero, heq]

end Tail

/-- One smooth transition works for all choices of spaces, operators,
orientations and representatives. The finite identity also covers every
intermediate endpoint inside the transition. -/
theorem one_smooth_axial_cut_preserves_the_full_cross_integral :
  ∀ lo hi : ℝ, 1 < lo → lo < hi → ∃ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≤ lo, χ t = 0 ∧ χ' t = 0) ∧
    (∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) ∧
    ∀ {X H : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R C : X →L[ℝ] H),
    (∀ x y, inner ℝ (R x) (C y) = inner ℝ (R y) (C x)) →
    ∀ σ : ℝ, σ ^ 2 = 1 → ∀ a β : ℝ → X,
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    (∀ᵐ t ∂Axial, C (β t) = R (a t)) →
    let c := fun t => 1 - χ t
    let old := fun t => 2 * ‖R (a t)‖ ^ 2
    let fresh := fun t => 2 * inner ℝ
      (c t • R (a t) - (σ * χ' t) • R (β t)) (c t • R (a t))
    let E := fun t => σ * inner ℝ (R (β t)) (C (β t))
    let boundary := fun t => χ t * (2 - χ t) * E t
    Integrable old Axial ∧ Integrable fresh Axial ∧
    (∀ T ≥ (1 : ℝ), (∫ t in Ioc 1 T, old t - fresh t ∂Axial) = boundary T) ∧
    (∀ T ≥ hi, (∫ t in Ioc 1 T, fresh t ∂Axial) = ∫ t, old t ∂Axial) ∧
    (∫ t, fresh t ∂Axial) = ∫ t, old t ∂Axial := by
  intro lo hi hlo hlt
  obtain ⟨χ, χ', hs, hdχ, hc, hrange, hleft, hright⟩ := choose_transition lo hi hlt
  refine ⟨χ, χ', hs, hdχ, hc, hrange, hleft, hright, ?_⟩
  intro X H _ _ _ _ _ _ R C hsym σ hσ a β ha hβ hstep hgraph c old fresh E boundary
  have hbase : χ 1 = 0 := (hleft 1 hlo.le).1
  have hhi : 1 ≤ hi := (hlo.trans hlt).le
  have hone (t : ℝ) (ht : hi ≤ t) : χ t = 1 := (hright t ht).1
  have hz (t : ℝ) (ht : hi ≤ t) : fresh t = 0 := by
    have hc0 : c t = 0 := by simp [c, hone t ht]
    simp only [fresh, hc0, zero_smul, inner_zero_right, mul_zero]
  obtain ⟨_, _, hcell, htail⟩ :=
    the_signed_axial_graph_has_its_exact_energy_tail R C hsym σ hσ a β ha hβ hstep hgraph
  have hm : Integrable old Axial :=
    ((R.lipschitzWith.comp_memLp (map_zero R) ha).norm.integrable_sq).const_mul 2
  have heq : ∀ᵐ t ∂Axial, E t = σ * inner ℝ (R (β t)) (R (a t)) := by
    filter_upwards [hgraph] with t ht
    unfold E
    rw [ht]
  have hfinite (T : ℝ) (hT : 1 ≤ T) :
      IntegrableOn (fun t => old t - fresh t) (Ioc 1 T) Axial ∧
      (∫ t in Ioc 1 T, old t - fresh t ∂Axial) = boundary T := by
    obtain ⟨hac, hd⟩ := hcell T hT
    exact cell_cross_balance (fun t => R (a t)) (fun t => R (β t))
      σ E χ χ' hs hdχ hbase heq hT hac hd
  have hf : Integrable fresh Axial :=
    extend_cross_integrability old fresh hhi hm (hfinite hi hhi).1 hz
  have hbalance (T : ℝ) (hT : 1 ≤ T) :
      (∫ t in Ioc 1 T, old t - fresh t ∂Axial) = boundary T :=
    (hfinite T hT).2
  have hafter := exact_after_cut old fresh E χ hhi hone hm hf htail hbalance
  exact ⟨hm, hf, hbalance, hafter,
    full_cross_integral old fresh hhi hf hz (hafter hi le_rfl)⟩

private theorem checkedExpected :
  ∀ lo hi : ℝ, 1 < lo → lo < hi → ∃ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≤ lo, χ t = 0 ∧ χ' t = 0) ∧
    (∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) ∧
    ∀ {X H : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R C : X →L[ℝ] H),
    (∀ x y, inner ℝ (R x) (C y) = inner ℝ (R y) (C x)) →
    ∀ σ : ℝ, σ ^ 2 = 1 → ∀ a β : ℝ → X,
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    (∀ᵐ t ∂Axial, C (β t) = R (a t)) →
    let c := fun t => 1 - χ t
    let old := fun t => 2 * ‖R (a t)‖ ^ 2
    let fresh := fun t => 2 * inner ℝ
      (c t • R (a t) - (σ * χ' t) • R (β t)) (c t • R (a t))
    let E := fun t => σ * inner ℝ (R (β t)) (C (β t))
    let boundary := fun t => χ t * (2 - χ t) * E t
    Integrable old Axial ∧ Integrable fresh Axial ∧
    (∀ T ≥ (1 : ℝ), (∫ t in Ioc 1 T, old t - fresh t ∂Axial) = boundary T) ∧
    (∀ T ≥ hi, (∫ t in Ioc 1 T, fresh t ∂Axial) = ∫ t, old t ∂Axial) ∧
    (∫ t, fresh t ∂Axial) = ∫ t, old t ∂Axial := one_smooth_axial_cut_preserves_the_full_cross_integral.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothAxialCutPreservesTheFullCrossIntegral
