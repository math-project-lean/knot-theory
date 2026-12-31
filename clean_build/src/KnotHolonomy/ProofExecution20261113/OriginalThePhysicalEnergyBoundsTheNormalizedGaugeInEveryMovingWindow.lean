import KnotHolonomy.ProofExecution20261113.OriginalQuaternionNormalizationKeepsTheCovariantDerivativeSmall
import KnotHolonomy.ProofExecution20261113.OriginalTheRightGaugeKeepsTheWeakTestAndTheFullSlabEnergy
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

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

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ENNReal
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Metric Set Filter
open OriginalQuaternionNormalizationKeepsTheCovariantDerivativeSmall

open private keep_energy from
  KnotHolonomy.ProofExecution20261113.OriginalTheRightGaugeKeepsTheWeakTestAndTheFullSlabEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEnergyBoundsTheNormalizedGaugeInEveryMovingWindow

local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ

private theorem finite_mass_floor {ι : Type} (m : ι → ℝ≥0∞)
    (hm : ∀ i, 0 < m i) (s : Finset ι) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ i ∈ s, c ≤ m i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_lt_one, ?_⟩
    simp
  | @insert i s _ ih =>
    obtain ⟨c, hc, hs⟩ := ih
    refine ⟨min (m i) c, lt_min (hm i) hc, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hs j hj)

private theorem positive_patch (μ : Measure X) [Measure.IsOpenPosMeasure μ]
    (U : Set X) (hU : IsOpen U) (z : X) (hz : z ∈ U)
    (r : ℝ) (hr : 0 < r) :
    0 < μ.restrict U (ball z r) := by
  rw [Measure.restrict_apply measurableSet_ball]
  exact (isOpen_ball.inter hU).measure_pos μ ⟨z, mem_ball_self hr, hz⟩

private theorem patch_in_larger_ball (x z : X) (r : ℝ)
    (hx : x ∈ ball z (r / 2)) :
    ball z (r / 2) ⊆ ball x r := by
  intro y hy
  have hyz : dist y z < r / 2 := mem_ball.mp hy
  have hzx : dist z x < r / 2 := by
    rw [dist_comm]
    exact mem_ball.mp hx
  exact mem_ball.mpr ((dist_triangle y z x).trans_lt (by linarith only [hyz, hzx]))

private theorem compact_mass_floor (μ : Measure X) [Measure.IsOpenPosMeasure μ]
    (U K : Set X) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x ∈ K, c ≤ μ.restrict U (ball x r) := by
  let V := fun z : K => ball (z : X) (r / 2)
  have hr' : 0 < r / 2 := half_pos hr
  have hc : K ⊆ ⋃ z : K, V z := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr'⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball) hc
  have hp (z : K) : 0 < μ.restrict U (V z) :=
    positive_patch μ U hU z (hKU z.property) _ hr'
  obtain ⟨c, hc', hm⟩ := finite_mass_floor (fun z => μ.restrict U (V z)) hp s
  refine ⟨c, hc', ?_⟩
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hs hx)
  exact (hm z hz).trans (measure_mono (patch_in_larger_ball x z r hxz))

private theorem oscillation_radius (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : X, y ∈ ball x r → L * dist x y ≤ ε / 2 := by
  have hp : 0 < L + 1 := by linarith
  refine ⟨(ε / 2) / (L + 1), div_pos (half_pos hε) hp, ?_⟩
  intro x y hy
  have hd := (lt_div_iff₀ hp).mp (mem_ball.mp hy)
  rw [dist_comm y x] at hd
  nlinarith only [hd, dist_nonneg (x := x) (y := y)]

private theorem point_error (q p u : Q) (hu : ‖u‖ = 1)
    (ε : ℝ) (hbad : ε ≤ |‖q‖ - 1|) (hclose : ‖q - p‖ ≤ ε / 2) :
    ε / 2 ≤ ‖p - u‖ := by
  have hqu := abs_norm_sub_norm_le q u
  rw [hu] at hqu
  have htri : ‖q - u‖ ≤ ‖q - p‖ + ‖p - u‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (q - p) (p - u)
  linarith only [hbad, hclose, hqu, htri]

private theorem large_on_ball (μ : Measure X) (U : Set X) (hU : IsOpen U)
    (w g : X → Q) (hg : ∀ᵐ y ∂μ.restrict U, ‖g y‖ = 1)
    (x : X) (r ε : ℝ)
    (hclose : ∀ y ∈ U, y ∈ ball x r → ‖w x - w y‖ ≤ ε / 2)
    (hbad : ε ≤ |‖w x‖ - 1|) :
    μ.restrict U (ball x r) ≤
      μ.restrict U {y | ENNReal.ofReal (ε / 2) ≤ ‖(w - g) y‖ₑ} := by
  apply measure_mono_ae
  filter_upwards [hg, ae_restrict_mem (μ := μ) hU.measurableSet] with y hy hyU
  intro hyb
  have hp := point_error (w x) (w y) (g y) hy ε hbad (hclose y hyU hyb)
  change ENNReal.ofReal (ε / 2) ≤ ‖w y - g y‖ₑ
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hp

private def budget (c a : ℝ≥0∞) : ℝ≥0∞ :=
  (a ^ (2 : ℝ≥0∞).toReal * c) ^ (1 / (2 : ℝ≥0∞).toReal)

private theorem budget_pos (c a : ℝ≥0∞) (hc : 0 < c) (ha : 0 < a) :
    0 < budget c a := by
  have hp : 0 ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_nonneg
  exact ENNReal.rpow_pos_of_nonneg
    (ENNReal.mul_pos_iff.mpr ⟨ENNReal.rpow_pos_of_nonneg ha hp, hc⟩) (div_nonneg zero_le_one hp)

private theorem budget_le (ν : Measure X) (f : X → Q) (c a : ℝ≥0∞)
    (hm : c ≤ ν {y | a ≤ ‖f y‖ₑ}) :
    budget c a ≤ eLpNorm f 2 ν := by
  let p := (2 : ℝ≥0∞).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hset : {y | a ≤ ‖f y‖ₑ} ⊆ {y | a ^ p ≤ ‖f y‖ₑ ^ p} := by
    intro y hy
    exact ENNReal.rpow_le_rpow hy hp
  have hmass := hm.trans (measure_mono hset)
  have hpow := ENNReal.rpow_le_rpow
    (mul_le_mul_of_nonneg_left hmass (bot_le : (0 : ℝ≥0∞) ≤ a ^ p))
    (div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) hp)
  exact hpow.trans (pow_mul_meas_ge_le_eLpNorm ν (p := 2) (f := f)
    (by norm_num) (by norm_num) (a ^ p))

private theorem uniform_separation (μ : Measure X) [Measure.IsOpenPosMeasure μ]
    (U K : Set X) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w g : X → Q,
      (∀ x ∈ K, ∀ y ∈ U, ‖w x - w y‖ ≤ L * dist x y) →
      (∀ᵐ y ∂μ.restrict U, ‖g y‖ = 1) →
      MemLp (w - g) 2 (μ.restrict U) →
      (eLpNorm (w - g) 2 (μ.restrict U)).toReal < δ →
      ∀ x ∈ K, |‖w x‖ - 1| < ε := by
  obtain ⟨r, hr, hosc⟩ := oscillation_radius L ε hL hε
  obtain ⟨c, hc, hmass⟩ := compact_mass_floor μ U K hU hK hKU r hr
  let a := ENNReal.ofReal (ε / 2)
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (half_pos hε)
  let b := min 1 (budget c a)
  have hb : 0 < b := lt_min zero_lt_one (budget_pos c a hc ha)
  have hb1 : b ≤ 1 := min_le_left _ _
  have ht : b ≠ ∞ := (hb1.trans_lt ENNReal.one_lt_top).ne
  refine ⟨b.toReal, ENNReal.toReal_pos hb.ne' ht, ?_⟩
  intro w g hw hg hmem hsmall x hx
  by_contra! hbad
  have hclose (y : X) (hy : y ∈ U) (hyb : y ∈ ball x r) :
      ‖w x - w y‖ ≤ ε / 2 :=
    (hw x hx y hy).trans (hosc x y hyb)
  have hlarge := large_on_ball μ U hU w g hg x r ε hclose hbad
  have hbound := budget_le (μ.restrict U) (w - g) c a ((hmass x hx).trans hlarge)
  have hle : b ≤ eLpNorm (w - g) 2 (μ.restrict U) :=
    (min_le_right _ _).trans hbound
  exact hsmall.not_ge (ENNReal.toReal_mono (memLp_iff.mp hmem).ne hle)

private theorem displacement (q : Q) (hq : q ≠ 0)
    (hp : ‖‖q‖⁻¹ • q‖ = 1) :
    ‖‖q‖⁻¹ • q - q‖ = |‖q‖ - 1| := by
  let p := ‖q‖⁻¹ • q
  have he : ‖q‖ • p = q := by
    unfold p
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_smul]
  have hd : p - q = (1 - ‖q‖) • p := by
    rw [sub_smul, he, one_smul]
  change ‖p - q‖ = _
  change ‖p‖ = 1 at hp
  rw [hd, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_sub_comm]

private theorem along_direction (f : X → Q) (x v : X)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  let γ := fun t : ℝ => x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have he : x = γ 0 := by simp [γ]
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ he

private theorem normalized_differentiable (w : X → Q) (x : X)
    (hw : DifferentiableAt ℝ w x) (hx : w x ≠ 0) :
    DifferentiableAt ℝ (fun y => ‖w y‖⁻¹ • w y) x := by
  have hr : DifferentiableAt ℝ (fun y => ‖w y‖) x := hw.norm ℝ hx
  have hi : DifferentiableAt ℝ (fun y => ‖w y‖⁻¹) x :=
    hr.inv (norm_ne_zero_iff.mpr hx)
  exact hi.smul hw

private theorem normalized_fderiv (w : X → Q) (x : X)
    (hw : DifferentiableAt ℝ w x) (hx : w x ≠ 0)
    (T : Q → Q)
    (hd : ∀ (f : ℝ → Q) (t : ℝ) (h : Q),
      f t = w x → HasDerivAt f h t →
      HasDerivAt (fun s => ‖f s‖⁻¹ • f s) (T h) t) :
    let P := fun y => ‖w y‖⁻¹ • w y
    DifferentiableAt ℝ P x ∧
      ∀ v : X, fderiv ℝ P x v = T (fderiv ℝ w x v) := by
  intro P
  have hP : DifferentiableAt ℝ P x := normalized_differentiable w x hw hx
  refine ⟨hP, ?_⟩
  intro v
  let f := fun t : ℝ => w (x + t • v)
  have hf : HasDerivAt f (fderiv ℝ w x v) 0 := along_direction w x v hw
  have h0 : f 0 = w x := by simp [f]
  have hdir : HasDerivAt (fun t : ℝ => P (x + t • v))
      (T (fderiv ℝ w x v)) 0 :=
    hd f 0 _ h0 hf
  exact (along_direction P x v hP).unique hdir

private theorem squared_bound (b v : Q) (h : ‖b‖ ≤ 2 * ‖v‖) :
    ‖b‖ₑ ^ 2 ≤ 4 * ‖v‖ₑ ^ 2 := by
  have he : ‖b‖ₑ ≤ 2 * ‖v‖ₑ := by
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_norm, ofReal_norm] at h'
    norm_num at h'
    exact h'
  calc
    ‖b‖ₑ ^ 2 ≤ (2 * ‖v‖ₑ) ^ 2 := pow_le_pow_left₀ bot_le he 2
    _ = 4 * ‖v‖ₑ ^ 2 := by rw [mul_pow]; norm_num

private theorem integral_bound (ν : Measure X) (α r : X → Q)
    (h : ∀ᵐ x ∂ν, ‖α x‖ ≤ 2 * ‖r x‖) :
    (∫⁻ x, ‖α x‖ₑ ^ 2 ∂ν) ≤ 4 * ∫⁻ x, ‖r x‖ₑ ^ 2 ∂ν := by
  rw [← lintegral_const_mul' 4 (fun x => ‖r x‖ₑ ^ 2) (by norm_num)]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  exact squared_bound _ _ hx

/- The comparison in a moving window only uses measurability of the inverse
   and of the physical error. Neither summand needs its own L² estimate. -/
private theorem move_error (ν : Measure X) (w g Y W : X → Q)
    (hi : AEStronglyMeasurable (fun x => (Y x)⁻¹) ν)
    (hy : ∀ᵐ x ∂ν, ‖Y x‖ = 1)
    (hw : ∀ᵐ x ∂ν, W x = w x * (Y x)⁻¹)
    (hg : ∀ᵐ x ∂ν, ‖g x‖ = 1)
    (hm : MemLp (w - g) 2 ν) :
    let G := fun x => g x * (Y x)⁻¹
    (∀ᵐ x ∂ν, ‖G x‖ = 1) ∧ MemLp (W - G) 2 ν ∧
      eLpNorm (W - G) 2 ν = eLpNorm (w - g) 2 ν := by
  intro G
  have hiso : ∀ᵐ x ∂ν, ‖(w - g) x * (Y x)⁻¹‖ = ‖(w - g) x‖ := by
    filter_upwards [hy] with x hx
    rw [norm_mul, norm_inv, hx, inv_one, mul_one]
  obtain ⟨hmem, he⟩ := keep_energy ν Y (w - g) hi hm hiso
  have hcmp : (fun x => (w - g) x * (Y x)⁻¹) =ᵐ[ν] W - G := by
    filter_upwards [hw] with x hx
    change (w x - g x) * (Y x)⁻¹ = W x - g x * (Y x)⁻¹
    rw [hx, sub_mul]
  refine ⟨?_, (memLp_congr_ae hcmp).mp hmem, (eLpNorm_congr_ae hcmp.symm).trans he⟩
  filter_upwards [hy, hg] with x hx hgx
  unfold G
  rw [norm_mul, norm_inv, hx, hgx, inv_one, mul_one]

theorem the_physical_energy_bounds_the_normalized_gauge_in_every_moving_window :
  ∀ U K : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U → Convex ℝ U → IsCompact K → K ⊆ U →
  ∀ (μ : Measure (EuclideanSpace ℝ (Fin 4))) [Measure.IsOpenPosMeasure μ]
    [IsLocallyFiniteMeasure μ], ∀ L : ℝ, 0 ≤ L →
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q : Quaternion ℝ, ‖q‖ = 1 → ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    let N := fun q : Quaternion ℝ => ‖q‖⁻¹ • q
    let dN := fun q h : Quaternion ℝ => ‖q‖⁻¹ • (h - ⟪N q, h⟫_ℝ • N q)
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w g Y W : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
      AEStronglyMeasurable (fun x => (Y x)⁻¹) (μ.restrict U) →
      (∀ᵐ x ∂μ.restrict U, ‖Y x‖ = 1) →
      (∀ᵐ x ∂μ.restrict U, W x = w x * (Y x)⁻¹) →
      (∀ᵐ x ∂μ.restrict U, ‖g x‖ = 1) →
      MemLp (w - g) 2 (μ.restrict U) →
      (eLpNorm (w - g) 2 (μ.restrict U)).toReal < δ →
      ContDiffOn ℝ 1 W U →
      (∀ y ∈ U, ‖fderiv ℝ W y‖ ≤ L) →
      let P := fun y => N (W y)
      (∀ x ∈ K,
        |‖W x‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖W x‖ ∧
        ‖P x‖ = 1 ∧ ρ (P x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ‖P x - W x‖ < 1 / 4 ∧ DifferentiableAt ℝ P x) ∧
      ∀ (i : Fin 4) (B C : EuclideanSpace ℝ (Fin 4) → Matrix2),
      (∀ x ∈ K, B x ∈ su2) → (∀ x ∈ K, C x ∈ su2) →
      let d := fun (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
        fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
      let v := fun y => d W y + ψ (B y) * W y - W y * ψ (C y)
      let b := fun y => d P y + ψ (B y) * P y - P y * ψ (C y)
      (∀ x ∈ K,
        d P x = dN (W x) (d W x) ∧
        ρ (b x) = ρ (d P x) + B x * ρ (P x) - ρ (P x) * C x ∧
        b x = ‖W x‖⁻¹ • (v x - ⟪P x, v x⟫_ℝ • P x) ∧
        b x = ‖W x‖⁻¹ • v x -
          ((1 / 2 : ℝ) * (‖W x‖⁻¹) ^ 3 * (2 * ⟪W x, v x⟫_ℝ)) • W x ∧
        ⟪P x, b x⟫_ℝ = 0 ∧ ‖b x‖ ≤ 2 * ‖v x‖) ∧
      ∀ r : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
      (∀ᵐ x ∂μ.restrict K, v x = r x * (Y x)⁻¹) →
      let α := fun y => -(b y * (P y)⁻¹)
      (∀ᵐ x ∂μ.restrict K, ‖α x‖ ≤ 2 * ‖r x‖) ∧
      (∫⁻ x, ‖α x‖ₑ ^ 2 ∂μ.restrict K) ≤
        4 * ∫⁻ x, ‖r x‖ₑ ^ 2 ∂μ.restrict K := by
  intro U K hU hconv hK hKU μ hμ hfin L hL
  have hzero : (0 : Matrix2) ∈ su2 := by
    rw [KnotHolonomy.Analysis.SU2AngularConnection.mem_su2]
    simp
  obtain ⟨ρ, ψ, he, ht, _, hnormal⟩ :=
    quaternion_normalization_keeps_the_covariant_derivative_small 0 0 hzero hzero
  refine ⟨ρ, ψ, he, ht, ?_, ?_⟩
  · intro q hq
    have hn : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
    have hu : ρ (‖q‖⁻¹ • q) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      (hnormal q hn).2.1
    rwa [hq, inv_one, one_smul] at hu
  intro N dN
  obtain ⟨δ, hδ, hsep⟩ := uniform_separation μ U K hU hK hKU L (1 / 4) hL (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro w g Y W hi hy heq hg hm hs hw hbound P
  let G := fun x => g x * (Y x)⁻¹
  obtain ⟨hG, hmem, hcost⟩ := move_error (μ.restrict U) w g Y W hi hy heq hg hm
  have hsmall : (eLpNorm (W - G) 2 (μ.restrict U)).toReal < δ := by
    rw [show eLpNorm (W - G) 2 (μ.restrict U) = _ from hcost]
    exact hs
  have hdiff (x : X) (hx : x ∈ U) : DifferentiableAt ℝ W x :=
    hw.differentiableOn_one.differentiableAt (hU.mem_nhds hx)
  have hlip (x : X) (hx : x ∈ K) (y : X) (hy' : y ∈ U) :
      ‖W x - W y‖ ≤ L * dist x y := by
    rw [dist_eq_norm]
    exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy' (hKU hx)
  have hnear := hsep W G hlip hG hmem hsmall
  have hl (x : X) (hx : x ∈ K) : 1 / 2 ≤ ‖W x‖ := by
    linarith only [(abs_lt.mp (hnear x hx)).1]
  have hn (x : X) (hx : x ∈ K) : W x ≠ 0 :=
    norm_pos_iff.mp (by linarith only [hl x hx])
  have hnormalized (x : X) (hx : x ∈ K) :
      DifferentiableAt ℝ P x ∧
        ∀ v : X, fderiv ℝ P x v = dN (W x) (fderiv ℝ W x v) := by
    obtain ⟨_, _, _, _, _, _, hd, _⟩ := hnormal (W x) (hn x hx)
    exact normalized_fderiv W x (hdiff x (hKU hx)) (hn x hx) (dN (W x))
      (fun f t h hft hf => (hd f t h hft hf).2)
  constructor
  · intro x hx
    obtain ⟨hp, hu, _⟩ := hnormal (W x) (hn x hx)
    exact ⟨hnear x hx, hl x hx, hp, hu,
      (displacement _ (hn x hx) hp).trans_lt (hnear x hx), (hnormalized x hx).1⟩
  intro i B C hB hC d v b
  have hrow (x : X) (hx : x ∈ K) :
      d P x = dN (W x) (d W x) ∧
      ρ (b x) = ρ (d P x) + B x * ρ (P x) - ρ (P x) * C x ∧
      b x = ‖W x‖⁻¹ • (v x - ⟪P x, v x⟫_ℝ • P x) ∧
      b x = ‖W x‖⁻¹ • v x -
        ((1 / 2 : ℝ) * (‖W x‖⁻¹) ^ 3 * (2 * ⟪W x, v x⟫_ℝ)) • W x ∧
      ⟪P x, b x⟫_ℝ = 0 ∧ ‖b x‖ ≤ 2 * ‖v x‖ := by
    have hd : d P x = dN (W x) (d W x) :=
      (hnormalized x hx).2 (EuclideanSpace.single i (1 : ℝ))
    obtain ⟨ρ', ψ', he', ht', _, hnormal'⟩ :=
      quaternion_normalization_keeps_the_covariant_derivative_small
        (B x) (C x) (hB x hx) (hC x hx)
    have eψ : ψ' = ψ := by
      apply ContinuousLinearMap.ext
      intro A
      exact (ht' A).trans (ht A).symm
    have eρ : ρ' = ρ := by
      apply ContinuousLinearMap.ext
      intro z
      obtain ⟨e00, e01, e10, e11⟩ := he z
      obtain ⟨f00, f01, f10, f11⟩ := he' z
      have h00 := f00.trans e00.symm
      have h01 := f01.trans e01.symm
      apply Matrix.ext
      intro j k
      fin_cases j <;> fin_cases k
      · exact h00
      · exact h01
      · exact f10.trans ((congrArg (fun z : ℂ => -star z) h01).trans e10.symm)
      · exact f11.trans ((congrArg star h00).trans e11.symm)
    subst ρ'
    subst ψ'
    obtain ⟨_, _, _, _, _, _, _, hD⟩ := hnormal' (W x) (hn x hx)
    obtain ⟨hmat, htan, hc, ho, _, htwo⟩ := hD (d W x)
    refine ⟨hd, ?_⟩
    unfold b
    rw [hd]
    exact ⟨hmat, htan, hc, ho, htwo (hl x hx)⟩
  refine ⟨hrow, ?_⟩
  intro r hr α
  have hyK : ∀ᵐ x ∂μ.restrict K, ‖Y x‖ = 1 :=
    ae_mono (Measure.restrict_mono hKU le_rfl) hy
  have hb : ∀ᵐ x ∂μ.restrict K, ‖α x‖ ≤ 2 * ‖r x‖ := by
    filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet, hyK, hr] with x hx hyx hrx
    have hp : ‖P x‖ = 1 := (hnormal (W x) (hn x hx)).1
    have hv : ‖v x‖ = ‖r x‖ := by
      rw [hrx, norm_mul, norm_inv, hyx, inv_one, mul_one]
    unfold α
    rw [norm_neg, norm_mul, norm_inv, hp, inv_one, mul_one, ← hv]
    exact (hrow x hx).2.2.2.2.2
  exact ⟨hb, integral_bound (μ.restrict K) α r hb⟩

private theorem checkedExpected :
  ∀ U K : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U → Convex ℝ U → IsCompact K → K ⊆ U →
  ∀ (μ : Measure (EuclideanSpace ℝ (Fin 4))) [Measure.IsOpenPosMeasure μ]
    [IsLocallyFiniteMeasure μ], ∀ L : ℝ, 0 ≤ L →
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q : Quaternion ℝ, ‖q‖ = 1 → ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    let N := fun q : Quaternion ℝ => ‖q‖⁻¹ • q
    let dN := fun q h : Quaternion ℝ => ‖q‖⁻¹ • (h - ⟪N q, h⟫_ℝ • N q)
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w g Y W : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
      AEStronglyMeasurable (fun x => (Y x)⁻¹) (μ.restrict U) →
      (∀ᵐ x ∂μ.restrict U, ‖Y x‖ = 1) →
      (∀ᵐ x ∂μ.restrict U, W x = w x * (Y x)⁻¹) →
      (∀ᵐ x ∂μ.restrict U, ‖g x‖ = 1) →
      MemLp (w - g) 2 (μ.restrict U) →
      (eLpNorm (w - g) 2 (μ.restrict U)).toReal < δ →
      ContDiffOn ℝ 1 W U →
      (∀ y ∈ U, ‖fderiv ℝ W y‖ ≤ L) →
      let P := fun y => N (W y)
      (∀ x ∈ K,
        |‖W x‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖W x‖ ∧
        ‖P x‖ = 1 ∧ ρ (P x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ‖P x - W x‖ < 1 / 4 ∧ DifferentiableAt ℝ P x) ∧
      ∀ (i : Fin 4) (B C : EuclideanSpace ℝ (Fin 4) → Matrix2),
      (∀ x ∈ K, B x ∈ su2) → (∀ x ∈ K, C x ∈ su2) →
      let d := fun (f : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
        fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
      let v := fun y => d W y + ψ (B y) * W y - W y * ψ (C y)
      let b := fun y => d P y + ψ (B y) * P y - P y * ψ (C y)
      (∀ x ∈ K,
        d P x = dN (W x) (d W x) ∧
        ρ (b x) = ρ (d P x) + B x * ρ (P x) - ρ (P x) * C x ∧
        b x = ‖W x‖⁻¹ • (v x - ⟪P x, v x⟫_ℝ • P x) ∧
        b x = ‖W x‖⁻¹ • v x -
          ((1 / 2 : ℝ) * (‖W x‖⁻¹) ^ 3 * (2 * ⟪W x, v x⟫_ℝ)) • W x ∧
        ⟪P x, b x⟫_ℝ = 0 ∧ ‖b x‖ ≤ 2 * ‖v x‖) ∧
      ∀ r : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
      (∀ᵐ x ∂μ.restrict K, v x = r x * (Y x)⁻¹) →
      let α := fun y => -(b y * (P y)⁻¹)
      (∀ᵐ x ∂μ.restrict K, ‖α x‖ ≤ 2 * ‖r x‖) ∧
      (∫⁻ x, ‖α x‖ₑ ^ 2 ∂μ.restrict K) ≤
        4 * ∫⁻ x, ‖r x‖ₑ ^ 2 ∂μ.restrict K := the_physical_energy_bounds_the_normalized_gauge_in_every_moving_window

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEnergyBoundsTheNormalizedGaugeInEveryMovingWindow
