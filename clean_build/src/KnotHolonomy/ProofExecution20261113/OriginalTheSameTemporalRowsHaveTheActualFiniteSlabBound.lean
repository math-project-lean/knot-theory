import KnotHolonomy.ProofExecution20261113.OriginalTheTemporalQuaternionGaugeDifferentiatesToTheSameMixedCurvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheTemporalQuaternionGaugeDifferentiatesToTheSameMixedCurvature
open Filter Topology

open MeasureTheory Set

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTemporalRowsHaveTheActualFiniteSlabBound

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Q := Quaternion ℝ

private theorem along_line (f : X → Q) (y v : X) (s : ℝ)
    (hf : DifferentiableAt ℝ f (y + s • v)) :
    HasDerivAt (fun t : ℝ => f (y + t • v))
      (fderiv ℝ f (y + s • v) v) s := by
  have h : HasDerivAt (fun t : ℝ => y + t • v) v s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add y
  exact hf.hasFDerivAt.comp_hasDerivAt s h

private theorem mixed_continuous (p q : X → Q) (u v x : X)
    (hp : ContDiffAt ℝ 1 p x) (hq : ContDiffAt ℝ 1 q x) :
    ContinuousAt (fun z => fderiv ℝ q z u - fderiv ℝ p z v +
      p z * q z - q z * p z) x := by
  have hq' : ContinuousAt (fun z => fderiv ℝ q z u) x :=
    (hq.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hp' : ContinuousAt (fun z => fderiv ℝ p z v) x :=
    (hp.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  exact ((hq'.sub hp').add (hp.continuousAt.mul hq.continuousAt)).sub
    (hq.continuousAt.mul hp.continuousAt)

-- Integrate the completed square with the actual length and integral.
private theorem cauchy_slab (a b : ℝ) (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ s in Icc a b, f s) ^ 2 ≤ (b - a) * ∫ s in Icc a b, f s ^ 2 := by
  let L := b - a
  let J := ∫ s in Icc a b, f s
  have hL : 0 < L := sub_pos.mpr hab
  have hc : IntegrableOn (fun _ : ℝ => J ^ 2) (Icc a b) :=
    continuousOn_const.integrableOn_Icc
  have hq : IntegrableOn (fun s => L ^ 2 * f s ^ 2) (Icc a b) :=
    (continuousOn_const.mul (hf.pow 2)).integrableOn_Icc
  have hm : IntegrableOn (fun s => 2 * L * J * f s) (Icc a b) :=
    (continuousOn_const.mul hf).integrableOn_Icc
  have h : (∫ s in Icc a b, 2 * L * J * f s) ≤
      ∫ s in Icc a b, L ^ 2 * f s ^ 2 + J ^ 2 := by
    apply integral_mono hm (hq.add hc)
    intro s
    change 2 * L * J * f s ≤ L ^ 2 * f s ^ 2 + J ^ 2
    nlinarith only [sq_nonneg (L * f s - J)]
  rw [integral_add hq hc, integral_const_mul, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc_of_le hab.le, smul_eq_mul] at h
  change 2 * L * J * J ≤ L ^ 2 * (∫ s in Icc a b, f s ^ 2) + L * J ^ 2 at h
  change J ^ 2 ≤ L * (∫ s in Icc a b, f s ^ 2)
  apply le_of_mul_le_mul_left _ hL
  nlinarith only [h]

private theorem slab_increment (a b t₀ t : ℝ) (hab : a < b)
    (h₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (f g : ℝ → Q) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (g s) s) :
    ‖f t - f t₀‖ ^ 2 ≤ (b - a) * ∫ s in Icc a b, ‖g s‖ ^ 2 := by
  have hsub := uIcc_subset_Icc h₀ ht
  have hint : IntervalIntegrable g volume t₀ t := (hg.mono hsub).intervalIntegrable
  have he : (∫ s in t₀..t, g s) = f t - f t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (hsub hs)) hint
  have hle : ‖f t - f t₀‖ ≤ ∫ s in Icc a b, ‖g s‖ := by
    rw [← he]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    exact setIntegral_mono_set hg.norm.integrableOn_Icc
      (Eventually.of_forall fun s => norm_nonneg (g s))
      (Eventually.of_forall fun _ hs => hsub (uIoc_subset_uIcc hs))
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
    (cauchy_slab a b hab (fun s => ‖g s‖) hg.norm)

private theorem two_squares (x y : Q) :
    ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
  have h : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hsq, sq_nonneg (‖x - y‖ - ‖y‖)]

theorem the_same_temporal_rows_have_the_actual_finite_slab_bound :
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
    ∀ (y : EuclideanSpace ℝ (Fin 4)) (a b : ℝ), a < b →
    let ℓ := fun t : ℝ => y + t • e 0
    (∀ s ∈ Icc a b, ℓ s ∈ U) →
    ∀ t₀ ∈ Icc a b, ∀ t ∈ Icc a b,
      (∀ j : Fin 4,
        HasDerivAt (fun s => a' j (ℓ s))
          (w (ℓ t) * F A (ℓ t) 0 j * star (w (ℓ t))) t ∧
        ‖deriv (fun s => a' j (ℓ s)) t‖ = ‖F A (ℓ t) 0 j‖ ∧
        ‖a' j (ℓ t) - a' j (ℓ t₀)‖ ^ 2 ≤
          (b - a) * ∫ s in Icc a b, ‖F A (ℓ s) 0 j‖ ^ 2) ∧
      (∑ j : Fin 4, ‖r j (ℓ t)‖ ^ 2) ≤
        2 * (∑ j : Fin 4, ‖r j (ℓ t₀)‖ ^ 2) +
        2 * (b - a) * (∑ j : Fin 4, ∫ s in Icc a b, ‖F A (ℓ s) 0 j‖ ^ 2) := by
  intro A B w U hU hA hB hw e d r a' hn hb hc hr F y a b hab ℓ hℓ t₀ h₀ t ht
  obtain ⟨_, _, _, _, _, _, _, _, hM⟩ :=
    the_temporal_quaternion_gauge_differentiates_to_the_same_mixed_curvature A B w
  have hbase := hM U hU
    (fun x hx j => (hA x hx j).differentiableAt (by norm_num))
    (fun x hx j => (hB x hx j).differentiableAt (by norm_num)) hw hn hb hc hr
  let g := fun j s => w (ℓ s) * F A (ℓ s) 0 j * star (w (ℓ s))
  have hline : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hg (j : Fin 4) : ContinuousOn (g j) (Icc a b) := by
    intro s hs
    have hxs := hℓ s hs
    have hwc : ContinuousAt (fun z => w (ℓ z)) s :=
      (hw _ hxs).continuousAt.comp (hline.continuousAt)
    have hfc : ContinuousAt (fun z => F A (ℓ z) 0 j) s :=
      (mixed_continuous (A 0) (A j) (e 0) (e j) (ℓ s)
        (hA _ hxs 0) (hA _ hxs j)).comp (hline.continuousAt)
    exact ((hwc.mul hfc).mul hwc.star).continuousWithinAt
  have hvalue (j : Fin 4) (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun z => a' j (ℓ z)) (g j s) s ∧
      ‖g j s‖ = ‖F A (ℓ s) 0 j‖ ∧ ‖a' j (ℓ s)‖ = ‖r j (ℓ s)‖ := by
    obtain ⟨_, _, _, _, hreg, heq, hnorm, hd, _⟩ := hbase (ℓ s) (hℓ s hs) j
    have he : d 0 (a' j) (ℓ s) = g j s := heq
    have hl : HasDerivAt (fun z => a' j (ℓ z)) (d 0 (a' j) (ℓ s)) s :=
      along_line (a' j) y (e 0) s hreg
    rw [he] at hl
    exact ⟨hl, (congrArg norm he.symm).trans hd, hnorm⟩
  have hinc (j : Fin 4) :
      ‖a' j (ℓ t) - a' j (ℓ t₀)‖ ^ 2 ≤
        (b - a) * ∫ s in Icc a b, ‖F A (ℓ s) 0 j‖ ^ 2 := by
    have hI : (∫ s in Icc a b, ‖g j s‖ ^ 2) =
        ∫ s in Icc a b, ‖F A (ℓ s) 0 j‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc
        (fun s hs => congrArg (fun z : ℝ => z ^ 2) (hvalue j s hs).2.1)
    rw [← hI]
    exact slab_increment a b t₀ t hab h₀ ht (fun s => a' j (ℓ s)) (g j)
      (hg j) (fun s hs => (hvalue j s hs).1)
  constructor
  · intro j
    have hv := hvalue j t ht
    exact ⟨hv.1, (congrArg norm hv.1.deriv).trans hv.2.1, hinc j⟩
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← (hvalue j t ht).2.2, ← (hvalue j t₀ h₀).2.2, mul_assoc 2 (b - a)]
    exact (two_squares _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hinc j) (by norm_num)))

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
    ∀ (y : EuclideanSpace ℝ (Fin 4)) (a b : ℝ), a < b →
    let ℓ := fun t : ℝ => y + t • e 0
    (∀ s ∈ Icc a b, ℓ s ∈ U) →
    ∀ t₀ ∈ Icc a b, ∀ t ∈ Icc a b,
      (∀ j : Fin 4,
        HasDerivAt (fun s => a' j (ℓ s))
          (w (ℓ t) * F A (ℓ t) 0 j * star (w (ℓ t))) t ∧
        ‖deriv (fun s => a' j (ℓ s)) t‖ = ‖F A (ℓ t) 0 j‖ ∧
        ‖a' j (ℓ t) - a' j (ℓ t₀)‖ ^ 2 ≤
          (b - a) * ∫ s in Icc a b, ‖F A (ℓ s) 0 j‖ ^ 2) ∧
      (∑ j : Fin 4, ‖r j (ℓ t)‖ ^ 2) ≤
        2 * (∑ j : Fin 4, ‖r j (ℓ t₀)‖ ^ 2) +
        2 * (b - a) * (∑ j : Fin 4, ∫ s in Icc a b, ‖F A (ℓ s) 0 j‖ ^ 2) := the_same_temporal_rows_have_the_actual_finite_slab_bound

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTemporalRowsHaveTheActualFiniteSlabBound
