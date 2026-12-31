import KnotHolonomy.ProofExecution20261113.OriginalTheSameTemporalRowsHaveTheActualFiniteSlabBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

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
open OriginalTheSameTemporalRowsHaveTheActualFiniteSlabBound
open Filter MeasureTheory Set WithLp

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMixedQuaternionRowEstimateIntegratesOnThePhysicalSlab

universe u

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Q := Quaternion ℝ
private abbrev Row := PiLp 2 (fun _ : Fin 4 => Q)

-- No regularity is needed off U. Extend by zero only to construct a measurable version.
private theorem on_tube {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {U : Set X} (hU : IsOpen U) {g : X → E} (hg : ContinuousOn g U)
    {l : Z → X} (hl : Measurable l) (hin : ∀ᵐ p ∂ρ, l p ∈ U) :
    AEStronglyMeasurable (fun p => g (l p)) ρ := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hb : Measurable (U.piecewise g (fun _ => 0)) :=
    hg.measurable_piecewise continuousOn_const hU.measurableSet
  refine (hb.comp hl).aestronglyMeasurable.congr ?_
  filter_upwards [hin] with p hp
  exact piecewise_eq_of_mem _ _ _ hp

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

variable {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]

-- Lift a single full-measure set of spatial points, keeping the universal time quantifier.
private theorem lift_times {a b : ℝ} {P : ℝ → Y → Prop}
    (hp : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, P t x) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)).prod μ, P p.1 p.2 := by
  let τ := volume.restrict (Icc a b)
  have ht : ∀ᵐ p ∂τ.prod μ, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Icc)
  have hx : ∀ᵐ p ∂τ.prod μ, ∀ t ∈ Icc a b, P t p.2 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hp
  filter_upwards [ht, hx] with p hpt hpx
  exact hpx _ hpt

-- Tonelli/Fubini gives square integrability on the time lines. Each coefficient is
-- dominated by the same row energy, so finite summation commutes with its integral.
private theorem split_row {τ : Measure ℝ} (c : ℝ → Row)
    (hm : AEStronglyMeasurable c τ)
    (hi : Integrable (fun s => ‖c s‖ ^ 2) τ) :
    (∑ j : Fin 4, ∫ s, ‖c s j‖ ^ 2 ∂τ) = ∫ s, ‖c s‖ ^ 2 ∂τ := by
  have hj (j : Fin 4) : Integrable (fun s => ‖c s j‖ ^ 2) τ := by
    have he : Continuous (fun z : Row => ‖z j‖ ^ 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => Q) j).norm.pow 2
    refine hi.mono' (he.comp_aestronglyMeasurable hm) ?_
    filter_upwards with s
    change ‖‖c s j‖ ^ 2‖ ≤ ‖c s‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun k : Fin 4 => ‖c s k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [← integral_finsetSum _ (fun j _ => hj j)]
  exact integral_congr_ae (Eventually.of_forall fun s =>
    (PiLp.norm_sq_eq_of_L2 _ (c s)).symm)

private theorem line_sums {a b : ℝ} {C : ℝ × Y → Row}
    (hC : MemLp C 2 ((volume.restrict (Icc a b)).prod μ)) :
    ∀ᵐ x ∂μ, (∑ j : Fin 4, ∫ s in Icc a b, ‖C (s, x) j‖ ^ 2) =
      ∫ s in Icc a b, ‖C (s, x)‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mp hC
  filter_upwards [hC.aestronglyMeasurable.prodMk_right, hi.prod_left_ae] with x hm hx
  exact split_row (fun s => C (s, x)) hm hx

private theorem dominated_energy {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (f : Z → Row) (g : Z → ℝ)
    (hm : AEStronglyMeasurable f ρ) (hi : Integrable g ρ)
    (hle : ∀ᵐ z ∂ρ, ‖f z‖ ^ 2 ≤ g z) :
    MemLp f 2 ρ ∧ (∫ z, ‖f z‖ ^ 2 ∂ρ) ≤ ∫ z, g z ∂ρ := by
  have hc : Continuous (fun z : Row => ‖z‖ ^ 2) := continuous_id.norm.pow 2
  have hf : Integrable (fun z => ‖f z‖ ^ 2) ρ := by
    refine hi.mono' (hc.comp_aestronglyMeasurable hm) ?_
    filter_upwards [hle] with z hz
    change ‖‖f z‖ ^ 2‖ ≤ g z
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  exact ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hf, integral_mono_ae hf hi hle⟩

-- The same majorant on Y controls every slice, including both endpoints.
private theorem integrate_majorant
    (a b : ℝ) (hab : a < b) (R : ℝ × Y → Row) (g : Y → ℝ)
    (hg : Integrable g μ)
    (hm : AEStronglyMeasurable R ((volume.restrict (Icc a b)).prod μ))
    (hs : ∀ t ∈ Icc a b, AEStronglyMeasurable (fun x => R (t, x)) μ)
    (hle : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, ‖R (t, x)‖ ^ 2 ≤ g x) :
    (∀ t ∈ Icc a b, MemLp (fun x => R (t, x)) 2 μ ∧
      (∫ x, ‖R (t, x)‖ ^ 2 ∂μ) ≤ ∫ x, g x ∂μ) ∧
    MemLp R 2 ((volume.restrict (Icc a b)).prod μ) ∧
    (∫ p, ‖R p‖ ^ 2 ∂(volume.restrict (Icc a b)).prod μ) ≤
      (b - a) * ∫ x, g x ∂μ := by
  constructor
  · intro t ht
    exact dominated_energy _ _ (hs t ht) hg (hle.mono fun _ hx => hx t ht)
  · let τ := volume.restrict (Icc a b)
    have hgp : Integrable (fun p : ℝ × Y => g p.2) (τ.prod μ) := hg.comp_snd τ
    have hb : ∀ᵐ p ∂τ.prod μ, ‖R p‖ ^ 2 ≤ g p.2 :=
      lift_times (P := fun t x => ‖R (t, x)‖ ^ 2 ≤ g x) hle
    obtain ⟨hR, hi⟩ := dominated_energy _ _ hm hgp hb
    refine ⟨hR, hi.trans_eq ?_⟩
    rw [integral_prod _ hgp]
    change (∫ _t in Icc a b, (∫ x, g x ∂μ)) = _
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]

private theorem curvature_majorant
    (a b t₀ : ℝ) (R C : ℝ × Y → Row)
    (h₀ : MemLp (fun x => R (t₀, x)) 2 μ)
    (hC : MemLp C 2 ((volume.restrict (Icc a b)).prod μ)) :
    let g := fun x => 2 * ‖R (t₀, x)‖ ^ 2 +
      2 * (b - a) * (∫ s in Icc a b, ‖C (s, x)‖ ^ 2)
    Integrable g μ ∧ (∫ x, g x ∂μ) =
      2 * (∫ x, ‖R (t₀, x)‖ ^ 2 ∂μ) +
      2 * (b - a) * (∫ p, ‖C p‖ ^ 2 ∂(volume.restrict (Icc a b)).prod μ) := by
  intro g
  have hi := (memLp_two_iff_integrable_sq_norm h₀.aestronglyMeasurable).mp h₀
  have hc := (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mp hC
  have hleft := hi.const_mul 2
  have hright := hc.integral_prod_right.const_mul (2 * (b - a))
  refine ⟨hleft.add hright, ?_⟩
  dsimp only [g]
  rw [integral_add hleft hright, integral_const_mul, integral_const_mul,
    integral_prod_symm _ hc]

theorem the_mixed_quaternion_row_estimate_integrates_on_the_physical_slab :
  ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U →
    (∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) x) →
    (∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) x) →
    (∀ x ∈ U, ContDiffAt ℝ 2 w x) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
    let r := fun j y => d j w y + B j y * w y - w y * A j y
    let a' := fun j y => -(r j y * star (w y))
    (∀ y ∈ U, ‖w y‖ = 1) →
    (∀ y ∈ U, B 0 y = 0) →
    (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) →
    (∀ y ∈ U, r 0 y = 0) →
    let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (x : EuclideanSpace ℝ (Fin 4)) i j =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
    ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
      (y : Y → EuclideanSpace ℝ (Fin 4)), Measurable y →
    ∀ a b : ℝ, a < b → ∀ t₀ ∈ Icc a b,
    let ν := (volume.restrict (Icc a b)).prod μ
    let ℓ := fun p : ℝ × Y => y p.2 + p.1 • e 0
    (∀ᵐ x ∂μ, ∀ t ∈ Icc a b, ℓ (t, x) ∈ U) →
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let R := fun p => (WithLp.toLp 2 (fun j => r j (ℓ p)) : V)
    let C := fun p => (WithLp.toLp 2 (fun j => F A (ℓ p) 0 j) : V)
    MemLp (fun x => R (t₀, x)) 2 μ → MemLp C 2 ν →
    (∀ t ∈ Icc a b, MemLp (fun x => R (t, x)) 2 μ ∧
      (∫ x, ‖R (t, x)‖ ^ 2 ∂μ) ≤
        2 * (∫ x, ‖R (t₀, x)‖ ^ 2 ∂μ) + 2 * (b - a) * (∫ p, ‖C p‖ ^ 2 ∂ν)) ∧
    MemLp R 2 ν ∧
    (∫ p, ‖R p‖ ^ 2 ∂ν) ≤
      2 * (b - a) * (∫ x, ‖R (t₀, x)‖ ^ 2 ∂μ) +
      2 * (b - a) ^ 2 * (∫ p, ‖C p‖ ^ 2 ∂ν) ∧
    AEStronglyMeasurable (fun p => w (ℓ p)) ν ∧ (∀ᵐ p ∂ν, ‖w (ℓ p)‖ = 1) := by
  intro A B w U hU hA hB hw e d r a' hn hb hc hr F Y mY μ sμ y hy
    a b hab t₀ ht₀ ν ℓ hℓ V R C h₀ hC
  have htube : ∀ᵐ p ∂ν, ℓ p ∈ U :=
    lift_times (P := fun t x => ℓ (t, x) ∈ U) hℓ
  have hm : Measurable ℓ :=
    (hy.comp measurable_snd).add (measurable_fst.smul measurable_const)
  have hwc : ContinuousOn w U := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  have hwμ : AEStronglyMeasurable (fun p => w (ℓ p)) ν :=
    on_tube hU hwc hm htube
  have hunit : ∀ᵐ p ∂ν, ‖w (ℓ p)‖ = 1 := htube.mono fun p hp => hn _ hp
  have hrc : ContinuousOn (fun z => (toLp 2 (fun j => r j z) : Row)) U :=
    residual_continuous A B w e U hA hB hw
  have hR : AEStronglyMeasurable R ν := on_tube hU hrc hm htube
  have hs : ∀ t ∈ Icc a b, AEStronglyMeasurable (fun x => R (t, x)) μ := by
    intro t ht
    have ht' : Measurable (fun x => ℓ (t, x)) := hm.comp (measurable_prodMk_left (x := t))
    exact on_tube hU hrc ht' (hℓ.mono fun _ hx => hx t ht)
  let g := fun x => 2 * ‖R (t₀, x)‖ ^ 2 +
    2 * (b - a) * (∫ s in Icc a b, ‖C (s, x)‖ ^ 2)
  obtain ⟨hgi, hge⟩ := curvature_majorant a b t₀ R C h₀ hC
  have hsum : ∀ᵐ x ∂μ, (∑ j : Fin 4, ∫ s in Icc a b, ‖C (s, x) j‖ ^ 2) =
      ∫ s in Icc a b, ‖C (s, x)‖ ^ 2 :=
    line_sums (a := a) (b := b) (μ := μ) (C := C) hC
  have hline : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, ‖R (t, x)‖ ^ 2 ≤ g x := by
    filter_upwards [hℓ, hsum] with x hx hcx
    intro t ht
    have h := the_same_temporal_rows_have_the_actual_finite_slab_bound
      A B w U hU hA hB hw hn hb hc hr (y x) a b hab hx t₀ ht₀ t ht
    change ‖R (t, x)‖ ^ 2 ≤ 2 * ‖R (t₀, x)‖ ^ 2 +
      2 * (b - a) * (∫ s in Icc a b, ‖C (s, x)‖ ^ 2)
    rw [PiLp.norm_sq_eq_of_L2 _ (R (t, x)), PiLp.norm_sq_eq_of_L2 _ (R (t₀, x)),
      ← hcx]
    exact h.2
  obtain ⟨hslice, hmem, hint⟩ :=
    integrate_majorant a b hab R g hgi hR hs hline
  refine ⟨?_, hmem, ?_, hwμ, hunit⟩
  · intro t ht
    exact ⟨(hslice t ht).1, (hslice t ht).2.trans_eq hge⟩
  · refine hint.trans_eq ?_
    have he : (∫ x, g x ∂μ) =
        2 * (∫ x, ‖R (t₀, x)‖ ^ 2 ∂μ) + 2 * (b - a) * (∫ p, ‖C p‖ ^ 2 ∂ν) := hge
    rw [he]
    ring

private theorem checkedExpected :
  ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U →
    (∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (A j) x) →
    (∀ x ∈ U, ∀ j, ContDiffAt ℝ 1 (B j) x) →
    (∀ x ∈ U, ContDiffAt ℝ 2 w x) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ f y (e i)
    let r := fun j y => d j w y + B j y * w y - w y * A j y
    let a' := fun j y => -(r j y * star (w y))
    (∀ y ∈ U, ‖w y‖ = 1) →
    (∀ y ∈ U, B 0 y = 0) →
    (∀ y ∈ U, ∀ j, d 0 (B j) y = 0) →
    (∀ y ∈ U, r 0 y = 0) →
    let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (x : EuclideanSpace ℝ (Fin 4)) i j =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
    ∀ (Y : Type u) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
      (y : Y → EuclideanSpace ℝ (Fin 4)), Measurable y →
    ∀ a b : ℝ, a < b → ∀ t₀ ∈ Icc a b,
    let ν := (volume.restrict (Icc a b)).prod μ
    let ℓ := fun p : ℝ × Y => y p.2 + p.1 • e 0
    (∀ᵐ x ∂μ, ∀ t ∈ Icc a b, ℓ (t, x) ∈ U) →
    let V := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let R := fun p => (WithLp.toLp 2 (fun j => r j (ℓ p)) : V)
    let C := fun p => (WithLp.toLp 2 (fun j => F A (ℓ p) 0 j) : V)
    MemLp (fun x => R (t₀, x)) 2 μ → MemLp C 2 ν →
    (∀ t ∈ Icc a b, MemLp (fun x => R (t, x)) 2 μ ∧
      (∫ x, ‖R (t, x)‖ ^ 2 ∂μ) ≤
        2 * (∫ x, ‖R (t₀, x)‖ ^ 2 ∂μ) + 2 * (b - a) * (∫ p, ‖C p‖ ^ 2 ∂ν)) ∧
    MemLp R 2 ν ∧
    (∫ p, ‖R p‖ ^ 2 ∂ν) ≤
      2 * (b - a) * (∫ x, ‖R (t₀, x)‖ ^ 2 ∂μ) +
      2 * (b - a) ^ 2 * (∫ p, ‖C p‖ ^ 2 ∂ν) ∧
    AEStronglyMeasurable (fun p => w (ℓ p)) ν ∧ (∀ᵐ p ∂ν, ‖w (ℓ p)‖ = 1) := the_mixed_quaternion_row_estimate_integrates_on_the_physical_slab.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheMixedQuaternionRowEstimateIntegratesOnThePhysicalSlab
