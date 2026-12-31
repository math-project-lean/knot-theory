import KnotHolonomy.ProofExecution20261113.OriginalTheSameTemporalRowsHaveTheActualFiniteSlabBound
import Mathlib.Analysis.InnerProductSpace.Calculus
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


namespace KnotHolonomy.ProofExecution20261113.OriginalOneWeightedTemporalPrimitiveControlsEveryActualMixedRow
private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Q := Quaternion ℝ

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


-- Keep the error square in the identity up to the step where the sign of W is known.
private theorem square_identity (u : ℝ) (z g : Q) :
    2 * u * ‖z‖ ^ 2 + u ^ 2 * (2 * ⟪z, g⟫_ℝ) =
      (u * ‖z‖ ^ 2 - u ^ 3 * ‖g‖ ^ 2) + u * ‖z + u • g‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

private theorem weighted_derivative
    (W : ℝ → ℝ) (z : ℝ → Q) (t : ℝ) (v : Q)
    (hw : HasDerivAt W 1 t) (hz : HasDerivAt z v t) :
    HasDerivAt (fun s => (W s) ^ 2 * ‖z s‖ ^ 2)
      (2 * W t * ‖z t‖ ^ 2 + (W t) ^ 2 * (2 * ⟪z t, v⟫_ℝ)) t := by
  have hs : HasDerivAt (fun s => W s ^ 2) (2 * W t) t := by
    have h : HasDerivAt (fun s => W s * W s) (1 * W t + W t * 1) t := hw.mul hw
    simpa only [pow_two, one_mul, mul_one, two_mul] using h
  exact hs.mul hz.norm_sq

-- The derivative is required on the closed interval only. The endpoints may agree.
private theorem primitive_integral
    (c b : ℝ) (hcb : c ≤ b) (P D : ℝ → ℝ)
    (hd : ∀ t ∈ Icc c b, HasDerivAt P (D t) t)
    (hD : ContinuousOn D (Icc c b)) :
    (∫ t in Icc c b, D t) = P b - P c := by
  have hu : uIcc c b = Icc c b := uIcc_of_le hcb
  have hi : IntervalIntegrable D volume c b := by
    have hh : ContinuousOn D (uIcc c b) := by rwa [hu]
    exact hh.intervalIntegrable
  have he : (∫ t in c..b, D t) = P b - P c := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi
    intro t ht
    exact hd t (by rwa [hu] at ht)
  rw [intervalIntegral.integral_of_le hcb] at he
  rw [integral_Icc_eq_integral_Ioc]
  exact he

-- Compare the two scalar densities before performing the time integration.
private theorem integrate_difference
    (c b : ℝ) (hcb : c ≤ b) (P D L H : ℝ → ℝ)
    (hd : ∀ t ∈ Icc c b, HasDerivAt P (D t) t)
    (hD : ContinuousOn D (Icc c b))
    (hL : ContinuousOn L (Icc c b))
    (hH : ContinuousOn H (Icc c b))
    (hle : ∀ t ∈ Icc c b, L t - H t ≤ D t) :
    (∫ t in Icc c b, L t) + P c ≤ P b + ∫ t in Icc c b, H t := by
  have hi : IntegrableOn L (Icc c b) := hL.integrableOn_Icc
  have hj : IntegrableOn H (Icc c b) := hH.integrableOn_Icc
  have hsub : IntegrableOn (fun t => L t - H t) (Icc c b) :=
    (hL.sub hH).integrableOn_Icc
  have hcomp : (∫ t in Icc c b, L t - H t) ≤ ∫ t in Icc c b, D t :=
    setIntegral_mono_on hsub hD.integrableOn_Icc measurableSet_Icc hle
  rw [integral_sub hi hj, primitive_integral c b hcb P D hd hD] at hcomp
  linarith only [hcomp]

private theorem weighted_line
    (c b : ℝ) (hcb : c ≤ b)
    (W : ℝ → ℝ) (z g : ℝ → Q)
    (hw : ∀ t : ℝ, HasDerivAt W 1 t)
    (hpos : ∀ t ∈ Icc c b, 0 ≤ W t)
    (hz : ∀ t ∈ Icc c b, HasDerivAt z (g t) t)
    (hg : ContinuousOn g (Icc c b)) :
    (∫ t in Icc c b, W t * ‖z t‖ ^ 2) + (W c) ^ 2 * ‖z c‖ ^ 2 ≤
      (W b) ^ 2 * ‖z b‖ ^ 2 + ∫ t in Icc c b, (W t) ^ 3 * ‖g t‖ ^ 2 := by
  let P := fun t => (W t) ^ 2 * ‖z t‖ ^ 2
  let D := fun t => 2 * W t * ‖z t‖ ^ 2 + (W t) ^ 2 * (2 * ⟪z t, g t⟫_ℝ)
  let L := fun t => W t * ‖z t‖ ^ 2
  let H := fun t => (W t) ^ 3 * ‖g t‖ ^ 2
  have hW : ContinuousOn W (Icc c b) :=
    fun t _ => (hw t).continuousAt.continuousWithinAt
  have hZ : ContinuousOn z (Icc c b) :=
    fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hD : ContinuousOn D (Icc c b) := by
    have hi : ContinuousOn (fun t => ⟪z t, g t⟫_ℝ) (Icc c b) := hZ.inner hg
    exact ((continuousOn_const.mul hW).mul (hZ.norm.pow 2)).add
      ((hW.pow 2).mul (continuousOn_const.mul hi))
  have hd : ∀ t ∈ Icc c b, HasDerivAt P (D t) t := fun t ht =>
    weighted_derivative W z t (g t) (hw t) (hz t ht)
  have hL : ContinuousOn L (Icc c b) := hW.mul (hZ.norm.pow 2)
  have hH : ContinuousOn H (Icc c b) := (hW.pow 3).mul (hg.norm.pow 2)
  refine integrate_difference c b hcb P D L H hd hD hL hH ?_
  intro t ht
  have he : D t = L t - H t + W t * ‖z t + W t • g t‖ ^ 2 :=
    square_identity (W t) (z t) (g t)
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (hpos t ht) (sq_nonneg _))

-- Transfer the estimate using equality of norms only on the part of the line in U.
private theorem transfer_line
    (a b c : ℝ) (hc : c ∈ Icc a b)
    (z g R C : ℝ → Q)
    (hg : ContinuousOn g (Icc a b))
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (g t) t)
    (hr : ∀ t ∈ Icc a b, ‖z t‖ = ‖R t‖)
    (hf : ∀ t ∈ Icc a b, ‖g t‖ = ‖C t‖) :
    let W := fun t : ℝ => 1 + t - a
    (∫ t in Icc c b, W t * ‖R t‖ ^ 2) + (W c) ^ 2 * ‖R c‖ ^ 2 ≤
      (W b) ^ 2 * ‖R b‖ ^ 2 + ∫ t in Icc c b, (W t) ^ 3 * ‖C t‖ ^ 2 := by
  intro W
  have hsub : Icc c b ⊆ Icc a b := fun _ ht => ⟨hc.1.trans ht.1, ht.2⟩
  have hder : ∀ t : ℝ, HasDerivAt W 1 t := fun t =>
    ((hasDerivAt_id' t).const_add 1).sub_const a
  have hpos : ∀ t ∈ Icc c b, 0 ≤ W t := by
    intro t ht
    change 0 ≤ 1 + t - a
    linarith only [(hsub ht).1]
  have hR : (∫ t in Icc c b, W t * ‖z t‖ ^ 2) =
      ∫ t in Icc c b, W t * ‖R t‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro t ht
    exact congrArg (fun u : ℝ => W t * u ^ 2) (hr t (hsub ht))
  have hC : (∫ t in Icc c b, (W t) ^ 3 * ‖g t‖ ^ 2) =
      ∫ t in Icc c b, (W t) ^ 3 * ‖C t‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro t ht
    exact congrArg (fun u : ℝ => (W t) ^ 3 * u ^ 2) (hf t (hsub ht))
  have hb : b ∈ Icc a b := ⟨hc.1.trans hc.2, le_rfl⟩
  rw [← hR, ← hC, ← hr c hc, ← hr b hb]
  exact weighted_line c b hc.2 W z g hder hpos
    (fun t ht => hz t (hsub ht)) (hg.mono hsub)

theorem one_weighted_temporal_primitive_controls_every_actual_mixed_row :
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
    let W := fun t : ℝ => 1 + t - a
    ∀ j : Fin 4, ∀ c ∈ Icc a b,
      (∫ t in Icc c b, W t * ‖r j (ℓ t)‖ ^ 2) + (W c) ^ 2 * ‖r j (ℓ c)‖ ^ 2 ≤
        (W b) ^ 2 * ‖r j (ℓ b)‖ ^ 2 +
          ∫ t in Icc c b, (W t) ^ 3 * ‖F A (ℓ t) 0 j‖ ^ 2 := by
  intro A B w U hU hA hB hw e d r a' hn hb hc hr F y a b hab ℓ hℓ W j c ht
  let z := fun s => a' j (ℓ s)
  let g := fun s => w (ℓ s) * F A (ℓ s) 0 j * star (w (ℓ s))
  have hline : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hg : ContinuousOn g (Icc a b) := by
    intro s hs
    have hxs := hℓ s hs
    have hwc : ContinuousAt (fun t => w (ℓ t)) s :=
      (hw _ hxs).continuousAt.comp hline.continuousAt
    have hfc : ContinuousAt (fun t => F A (ℓ t) 0 j) s :=
      (mixed_continuous (A 0) (A j) (e 0) (e j) (ℓ s)
        (hA _ hxs 0) (hA _ hxs j)).comp hline.continuousAt
    exact ((hwc.mul hfc).mul hwc.star).continuousWithinAt
  have hrow := the_same_temporal_rows_have_the_actual_finite_slab_bound
    A B w U hU hA hB hw hn hb hc hr y a b hab hℓ b ⟨hab.le, le_rfl⟩
  have hvalues (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt z (g s) s ∧ ‖g s‖ = ‖F A (ℓ s) 0 j‖ := by
    have h := (hrow s hs).1 j
    have hd : HasDerivAt z (g s) s := h.1
    exact ⟨hd, (congrArg norm hd.deriv.symm).trans h.2.1⟩
  have hnorm (s : ℝ) (hs : s ∈ Icc a b) : ‖z s‖ = ‖r j (ℓ s)‖ := by
    change ‖-(r j (ℓ s) * star (w (ℓ s)))‖ = _
    rw [norm_neg, norm_mul, norm_star, hn _ (hℓ s hs), mul_one]
  exact transfer_line a b c ht z g (fun s => r j (ℓ s)) (fun s => F A (ℓ s) 0 j)
    hg (fun s hs => (hvalues s hs).1) hnorm (fun s hs => (hvalues s hs).2)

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
    let W := fun t : ℝ => 1 + t - a
    ∀ j : Fin 4, ∀ c ∈ Icc a b,
      (∫ t in Icc c b, W t * ‖r j (ℓ t)‖ ^ 2) + (W c) ^ 2 * ‖r j (ℓ c)‖ ^ 2 ≤
        (W b) ^ 2 * ‖r j (ℓ b)‖ ^ 2 +
          ∫ t in Icc c b, (W t) ^ 3 * ‖F A (ℓ t) 0 j‖ ^ 2 := one_weighted_temporal_primitive_controls_every_actual_mixed_row

end KnotHolonomy.ProofExecution20261113.OriginalOneWeightedTemporalPrimitiveControlsEveryActualMixedRow
