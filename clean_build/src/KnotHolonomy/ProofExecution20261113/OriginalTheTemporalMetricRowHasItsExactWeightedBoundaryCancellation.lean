import KnotHolonomy.ProofExecution20261113.OriginalTheQuaternionTimeRowControlsTheFullDirichletGraph
import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
open OriginalTheQuaternionTimeRowControlsTheFullDirichletGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTemporalMetricRowHasItsExactWeightedBoundaryCancellation

universe u

private abbrev E := Quaternion ℝ
private abbrev F := PiLp 2 (fun _ : Fin 4 => E)

private def firstRow (C : Matrix2) : E :=
  ⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩

private def row (B A : Matrix2) (x h : E) : E :=
  h + firstRow B * x - x * firstRow A

private theorem velocity {U : ℝ → E} (h : ContDiff ℝ 1 U) (t : ℝ) :
    HasDerivAt U (deriv U t) t :=
  (h.differentiable (by decide) t).hasDerivAt

private theorem row_derivative
    (B A : Matrix2) (hB : B ∈ su2) (hA : A ∈ su2)
    (U : ℝ → E) (hU : ContDiff ℝ 1 U) (t : ℝ) :
    HasDerivAt (fun s => ‖U s‖ ^ 2)
      (2 * ⟪U t, row B A (U t) (deriv U t)⟫_ℝ) t := by
  obtain ⟨_, ψ, _, hψ, _, _, _, _, _, _, _, hD⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames B A hB hA
  have h := (hD.2.2.2.2 U t (deriv U t) (velocity hU t)).1
  change HasDerivAt (fun s => ‖U s‖ ^ 2)
    (2 * ⟪U t, deriv U t + ψ B * U t - U t * ψ A⟫_ℝ) t at h
  rw [hψ B, hψ A] at h
  exact h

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

private theorem on_lines {P : ℝ × X → Prop}
    (h : ∀ᵐ p ∂slab μ a b, P p) :
    ∀ᵐ y ∂μ, ∀ᵐ t ∂volume.restrict (Icc a b), P (t, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := volume.restrict (Icc a b))).quasiMeasurePreserving.ae h)

private def test (B A : ℝ × X → Matrix2) (q : PairSpace μ a b) : Prop :=
  ∀ᵐ y ∂μ, ∃ U : ℝ → E,
    ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
    ∀ᵐ t ∂volume.restrict (Icc a b),
      U t = q.fst (t, y) ∧
      q.snd (t, y) 0 = row (B (t, y)) (A (t, y)) (U t) (deriv U t)


/- All scalar multipliers are bounded on the time interval.  The space
factor need not have finite mass, so the integrable factor comes from
the two actual L² representatives. -/
private theorem bounded_weight
    (h : ℝ → ℝ) (hc : Continuous h) :
    ∃ C : ℝ, ∀ᵐ p ∂slab μ a b, ‖h p.1‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hc.continuousOn
  have ht : ∀ᵐ p ∂slab μ a b, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)
  exact ⟨C, ht.mono fun p hp => hC p.1 hp⟩

private theorem weighted_integrable
    (h : ℝ → ℝ) (hc : Continuous h)
    (g : ℝ × X → ℝ) (hg : Integrable g (slab μ a b)) :
    Integrable (fun p => h p.1 * g p) (slab μ a b) := by
  obtain ⟨C, hC⟩ := bounded_weight (μ := μ) (a := a) (b := b) h hc
  exact hg.bdd_mul (hc.measurable.comp measurable_fst).aestronglyMeasurable hC

omit [SigmaFinite μ] in
private theorem row_integrable
    (q : PairSpace μ a b) (d : Values μ a b)
    (hd : ∀ᵐ p ∂slab μ a b, d p = q.snd p 0) :
    Integrable (fun p => ⟪q.snd p 0, q.fst p⟫_ℝ) (slab μ a b) := by
  apply (L2.integrable_inner (𝕜 := ℝ) d q.fst).congr
  filter_upwards [hd] with p hp
  exact congrArg (fun z : E => ⟪z, q.fst p⟫_ℝ) hp

omit [SigmaFinite μ] in
private theorem square_integrable
    (q : PairSpace μ a b) :
    Integrable (fun p => ‖q.fst p‖ ^ 2) (slab μ a b) := by
  apply (L2.integrable_inner (𝕜 := ℝ) q.fst q.fst).congr
  exact Eventually.of_forall fun p => real_inner_self_eq_norm_sq (q.fst p)

private theorem weight_continuous
    {h k : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (k t) t) :
    Continuous h :=
  continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt

/- On a single line the derivative used for the fundamental theorem
is defined everywhere.  In particular, no choice of representative of
the time row at the two endpoints enters this step. -/
private def energy (U : ℝ → E) (t : ℝ) : ℝ := ‖U t‖ ^ 2

private def productDerivative (U : ℝ → E) (h k : ℝ → ℝ) (t : ℝ) : ℝ :=
  k t * energy U t + h t * deriv (energy U) t

private theorem energy_smooth
    {U : ℝ → E} (hU : ContDiff ℝ 1 U) :
    ContDiff ℝ 1 (energy U) :=
  ContDiff.norm_sq ℝ hU

private theorem product_has_deriv
    {U : ℝ → E} (hU : ContDiff ℝ 1 U)
    {h k : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (k t) t) (t : ℝ) :
    HasDerivAt (fun s => h s * energy U s) (productDerivative U h k t) t := by
  have hE : HasDerivAt (energy U) (deriv (energy U) t) t :=
    ((energy_smooth hU).differentiable (by decide) t).hasDerivAt
  exact (hh t).mul hE

private theorem product_derivative_continuous
    {U : ℝ → E} (hU : ContDiff ℝ 1 U)
    {h k : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (k t) t) (hk : Continuous k) :
    Continuous (productDerivative U h k) := by
  have he := energy_smooth hU
  exact (hk.mul he.continuous).add
    ((weight_continuous hh).mul (he.continuous_deriv (by decide)))

private theorem boundary_integral
    (hab : a < b) {U : ℝ → E} (hU : ContDiff ℝ 1 U)
    (ha : U a = 0) (hb : U b = 0)
    {h k : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (k t) t) (hk : Continuous k) :
    (∫ t in Icc a b, productDerivative U h k t) = 0 := by
  have hi : IntervalIntegrable (productDerivative U h k) volume a b :=
    (product_derivative_continuous hU hh hk).intervalIntegrable a b
  have hder : ∀ t ∈ uIcc a b, HasDerivAt (fun s => h s * energy U s)
      (productDerivative U h k t) t :=
    fun t _ => product_has_deriv hU hh t
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi]
  simp [energy, ha, hb]

private theorem metric_product
    (U : ℝ → E) (hU : ContDiff ℝ 1 U)
    (B A : Matrix2) (hB : B ∈ su2) (hA : A ∈ su2)
    (h k : ℝ → ℝ) (t : ℝ) :
    productDerivative U h k t =
      k t * ‖U t‖ ^ 2 +
        2 * (h t * ⟪row B A (U t) (deriv U t), U t⟫_ℝ) := by
  have hd : deriv (energy U) t =
      2 * ⟪U t, row B A (U t) (deriv U t)⟫_ℝ :=
    (row_derivative B A hB hA U hU t).deriv
  unfold productDerivative
  rw [hd, real_inner_comm _ (U t), mul_left_comm (h t) 2, energy]

private def sumRow (q : PairSpace μ a b) (h k : ℝ → ℝ) (p : ℝ × X) : ℝ :=
  k p.1 * ‖q.fst p‖ ^ 2 +
    2 * (h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ)

omit [SigmaFinite μ] in
private theorem line_substitution
    (B A : ℝ × X → Matrix2) (q : PairSpace μ a b) (h k : ℝ → ℝ)
    (y : X) (U : ℝ → E) (hU : ContDiff ℝ 1 U)
    (hc : ∀ᵐ t ∂volume.restrict (Icc a b), B (t, y) ∈ su2 ∧ A (t, y) ∈ su2)
    (hr : ∀ᵐ t ∂volume.restrict (Icc a b),
      U t = q.fst (t, y) ∧
      q.snd (t, y) 0 = row (B (t, y)) (A (t, y)) (U t) (deriv U t)) :
    (fun t => sumRow q h k (t, y)) =ᵐ[volume.restrict (Icc a b)]
      productDerivative U h k := by
  filter_upwards [hc, hr] with t ht he
  change k t * ‖q.fst (t, y)‖ ^ 2 +
      2 * (h t * ⟪q.snd (t, y) 0, q.fst (t, y)⟫_ℝ) =
        productDerivative U h k t
  rw [← he.1, he.2]
  exact (metric_product U hU _ _ ht.1 ht.2 h k t).symm

private theorem lines_vanish
    (B A : ℝ × X → Matrix2) (hab : a < b)
    (hBA : ∀ᵐ p ∂slab μ a b, B p ∈ su2 ∧ A p ∈ su2)
    (q : PairSpace μ a b) (hq : test B A q)
    {h k : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (k t) t) (hk : Continuous k) :
    ∀ᵐ y ∂μ, (∫ t in Icc a b, sumRow q h k (t, y)) = 0 := by
  unfold test at hq
  filter_upwards [hq, on_lines hBA] with y hy hc
  obtain ⟨U, hU, ha, hb, hr⟩ := hy
  exact (integral_congr_ae (line_substitution B A q h k y U hU hc hr)).trans
    (boundary_integral hab hU ha hb hh hk)

private theorem slab_vanish
    (q : PairSpace μ a b) (h k : ℝ → ℝ)
    (hi : Integrable (sumRow q h k) (slab μ a b))
    (hl : ∀ᵐ y ∂μ, (∫ t in Icc a b, sumRow q h k (t, y)) = 0) :
    (∫ p, sumRow q h k p ∂slab μ a b) = 0 := by
  refine (integral_prod_symm (sumRow q h k) hi).trans ?_
  exact (integral_congr_ae hl).trans (integral_zero _ _)

omit [SigmaFinite μ] in
private theorem split_integral
    (q : PairSpace μ a b) (h k : ℝ → ℝ)
    (hi : Integrable (fun p => h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ) (slab μ a b))
    (hj : Integrable (fun p => k p.1 * ‖q.fst p‖ ^ 2) (slab μ a b))
    (hz : (∫ p, sumRow q h k p ∂slab μ a b) = 0) :
    2 * (∫ p, h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ ∂slab μ a b) =
      -(∫ p, k p.1 * ‖q.fst p‖ ^ 2 ∂slab μ a b) := by
  unfold sumRow at hz
  rw [integral_add hj (hi.const_mul 2), integral_const_mul] at hz
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)

theorem the_temporal_metric_row_has_its_exact_weighted_boundary_cancellation :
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
    ∀ q : W, Test q →
      ∀ (h k : ℝ → ℝ), (∀ t, HasDerivAt h (k t) t) → Continuous k →
        Integrable (fun p => h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ) ν ∧
        Integrable (fun p => k p.1 * ‖q.fst p‖ ^ 2) ν ∧
        2 * (∫ p, h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ ∂ν) =
          -(∫ p, k p.1 * ‖q.fst p‖ ^ 2 ∂ν) := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA q hq h k hh hk
  obtain ⟨D, hD, hrow⟩ :=
    the_quaternion_time_row_controls_the_full_dirichlet_graph X μ a b B A hab hBA
  obtain ⟨d, hd, _, _⟩ := hrow q ((hD q).mpr hq)
  have hi := weighted_integrable h (weight_continuous hh) _ (row_integrable q d hd)
  have hj := weighted_integrable k hk _ (square_integrable q)
  refine ⟨hi, hj, split_integral q h k hi hj ?_⟩
  exact slab_vanish q h k (hj.add (hi.const_mul 2))
    (lines_vanish B A hab hBA q hq hh hk)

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
    ∀ q : W, Test q →
      ∀ (h k : ℝ → ℝ), (∀ t, HasDerivAt h (k t) t) → Continuous k →
        Integrable (fun p => h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ) ν ∧
        Integrable (fun p => k p.1 * ‖q.fst p‖ ^ 2) ν ∧
        2 * (∫ p, h p.1 * ⟪q.snd p 0, q.fst p⟫_ℝ ∂ν) =
          -(∫ p, k p.1 * ‖q.fst p‖ ^ 2 ∂ν) := the_temporal_metric_row_has_its_exact_weighted_boundary_cancellation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTemporalMetricRowHasItsExactWeightedBoundaryCancellation
