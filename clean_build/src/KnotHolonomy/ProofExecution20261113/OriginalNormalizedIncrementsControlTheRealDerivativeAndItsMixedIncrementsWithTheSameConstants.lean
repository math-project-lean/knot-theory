import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 39000000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedIncrementsControlTheRealDerivativeAndItsMixedIncrementsWithTheSameConstants

section Estimates

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The displacement domain is a ball about zero. Normalization at zero uses
the value of inversion in ℝ and requires no lower bound on the displacement. -/
private theorem normalized_ball_estimate
    (g : E → F) (G : E → E →L[ℝ] F)
    {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hg : ∀ z : E, ‖z‖ ≤ d → HasFDerivAt g (G z) z)
    (hG : ∀ z : E, ‖z‖ ≤ d → ‖G z‖ ≤ C)
    (v : E) (hv : ‖v‖ ≤ d) :
    ‖‖v‖⁻¹ • (g v - g 0)‖ ≤ C := by
  by_cases hz : v = 0
  · simpa [hz] using hC
  let S := Metric.closedBall (0 : E) d
  have hconv : Convex ℝ S := convex_closedBall _ _
  have hzero : (0 : E) ∈ S := by
    simpa [S, Metric.mem_closedBall] using hd.le
  have hmem : v ∈ S := by
    simpa [S, Metric.mem_closedBall] using hv
  have hradius : ∀ z ∈ S, ‖z‖ ≤ d := by
    intro z hz'
    simpa [S, Metric.mem_closedBall] using hz'
  have hwithin : ∀ z ∈ S, HasFDerivWithinAt g (G z) S z := by
    intro z hzs
    exact (hg z (hradius z hzs)).hasFDerivWithinAt
  have hbound : ∀ z ∈ S, ‖G z‖ ≤ C := by
    intro z hzs
    exact hG z (hradius z hzs)
  have hstep : ‖g v - g 0‖ ≤ C * ‖v - 0‖ :=
    hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hwithin hbound hzero hmem
  rw [sub_zero] at hstep
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
  exact (inv_mul_le_iff₀ hvpos).mpr (by rwa [mul_comm ‖v‖])

/-- Subtract the translates before taking their increment. This keeps the
derivative bound for the difference, including its original constant. -/
private theorem simultaneous_translation
    (f : E → F) (D : E → E →L[ℝ] F)
    {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (x y : E)
    (hx : ∀ z : E, ‖z‖ ≤ d → HasFDerivAt f (D (x + z)) (x + z))
    (hy : ∀ z : E, ‖z‖ ≤ d → HasFDerivAt f (D (y + z)) (y + z))
    (hpair : ∀ z : E, ‖z‖ ≤ d → ‖D (x + z) - D (y + z)‖ ≤ C)
    (v : E) (hv : ‖v‖ ≤ d) :
    ‖‖v‖⁻¹ • (f (x + v) - f x) - ‖v‖⁻¹ • (f (y + v) - f y)‖ ≤ C := by
  let g := fun z : E => f (x + z) - f (y + z)
  let G := fun z : E => D (x + z) - D (y + z)
  have hg : ∀ z : E, ‖z‖ ≤ d → HasFDerivAt g (G z) z := by
    intro z hz
    have hx' : HasFDerivAt (fun u => f (x + u)) (D (x + z)) z :=
      (hasFDerivAt_comp_add_left x).mpr (hx z hz)
    have hy' : HasFDerivAt (fun u => f (y + u)) (D (y + z)) z :=
      (hasFDerivAt_comp_add_left y).mpr (hy z hz)
    exact hx'.sub hy'
  have hstep := normalized_ball_estimate g G hd hC hg hpair v hv
  have hcomm : g v - g 0 =
      (f (x + v) - f x) - (f (y + v) - f y) := by
    simp only [g, add_zero]
    exact sub_sub_sub_comm _ _ _ _
  rw [hcomm, smul_sub] at hstep
  exact hstep

/-- Along a positive ray the norm of a unit displacement times t equals t.
The ordinary derivative on this ray therefore recovers the normalized limit. -/
private theorem ray_limit
    (f : E → F) (x : E) (L : E →L[ℝ] F)
    (hf : HasFDerivAt f L x) (e : E) (he : ‖e‖ = 1) :
    Tendsto (fun t : ℝ => ‖t • e‖⁻¹ • (f (x + t • e) - f x))
      (𝓝[>] 0) (𝓝 (L e)) := by
  let γ := fun t : ℝ => x + t • e
  have hγ : HasDerivAt γ e 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • e) e 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e
    exact hlin.const_add x
  have hbase : x = γ 0 := by simp [γ]
  have hcomp : HasDerivAt (f ∘ γ) (L e) 0 :=
    hf.comp_hasDerivAt_of_eq 0 hγ hbase
  have hslope :
      Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • e) - f x))
        (𝓝[>] 0) (𝓝 (L e)) := by
    simpa only [Function.comp_apply, γ, zero_add, zero_smul, add_zero] using
      hcomp.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht', he, mul_one]

/-- A single radius works for all terms of a finite difference. The limit
is taken after forming the difference in F, before passing to operator norms. -/
private theorem operator_bound_of_ray_limits
    {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (R : E → F) (L : E →L[ℝ] F)
    (hR : ∀ v : E, ‖v‖ ≤ d → ‖R v‖ ≤ C)
    (hlim : ∀ e : E, ‖e‖ = 1 →
      Tendsto (fun t : ℝ => R (t • e)) (𝓝[>] 0) (𝓝 (L e))) :
    ‖L‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro e he
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < d :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)
  have hdisplacement : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • e‖ ≤ d := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht htd
    have ht' : 0 < t := ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht', he, mul_one]
    exact htd.le
  have hnorm : Tendsto (fun t : ℝ => ‖R (t • e)‖)
      (𝓝[>] 0) (𝓝 ‖L e‖) :=
    (hlim e he).norm
  apply le_of_tendsto hnorm
  filter_upwards [hdisplacement] with t ht
  exact hR (t • e) ht

end Estimates

theorem the_real_normalized_translates_give_both_the_holder_and_mixed_bounds_of_the_frechet_derivative :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (U : Set E) (d M : ℝ), 0 < d → 0 ≤ M → ∀ f : E → F,
      let V := {y : E | ∃ x ∈ U, ∃ h : E, ‖h‖ ≤ 2*d ∧ y = x + h}
      let D := fderiv ℝ f
      let Q := fun v x : E => ‖v‖⁻¹ • (f (x + v) - f x)
      (∀ x ∈ V, HasFDerivAt f (D x) x ∧ ‖D x‖ ≤ M) →
      (∀ v : E, ‖v‖ ≤ d → ∀ x ∈ U, ‖Q v x‖ ≤ M) ∧
      (∀ (p A : ℝ), 0 < p → 0 ≤ A →
        (∀ x ∈ V, ∀ y ∈ V, ‖D x - D y‖ ≤ A * dist x y ^ p) →
        ∀ v : E, ‖v‖ ≤ d → ∀ x ∈ U, ∀ y ∈ U,
          ‖Q v x - Q v y‖ ≤ A * dist x y ^ p) ∧
      (∀ (p A : ℝ), 0 < p → 0 ≤ A →
        (∀ v : E, ‖v‖ ≤ d → ∀ x ∈ U, ∀ y ∈ U,
          ‖Q v x - Q v y‖ ≤ A * dist x y ^ p) →
        ∀ x ∈ U, ∀ y ∈ U, ‖D x - D y‖ ≤ A * dist x y ^ p) ∧
      ∀ (p q A : ℝ), 0 < p → 0 < q → 0 ≤ A →
        (∀ v : E, ‖v‖ ≤ d → ∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
          ‖(Q v ((x + k) + h) - Q v (x + k)) - (Q v (x + h) - Q v x)‖ ≤
            A * ‖h‖ ^ p * ‖k‖ ^ q) →
        ∀ x ∈ U, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
          ‖(D ((x + k) + h) - D (x + k)) - (D (x + h) - D x)‖ ≤
            A * ‖h‖ ^ p * ‖k‖ ^ q := by
  intro E F _ _ _ _ U d M hd hM f V D Q hdiff
  have hshift : ∀ x ∈ U, ∀ z : E, ‖z‖ ≤ d → x + z ∈ V := by
    intro x hx z hz
    exact ⟨x, hx, z, by linarith, rfl⟩
  have hbase : ∀ x ∈ U, x ∈ V := by
    intro x hx
    have hz : ‖(0 : E)‖ ≤ d := by simpa using hd.le
    simpa only [add_zero] using hshift x hx 0 hz
  have hder : ∀ x ∈ U, ∀ z : E, ‖z‖ ≤ d →
      HasFDerivAt f (D (x + z)) (x + z) := by
    intro x hx z hz
    exact (hdiff (x + z) (hshift x hx z hz)).1
  have hlim : ∀ x ∈ V, ∀ e : E, ‖e‖ = 1 →
      Tendsto (fun t : ℝ => Q (t • e) x) (𝓝[>] 0) (𝓝 (D x e)) := by
    intro x hx e he
    exact ray_limit f x (D x) (hdiff x hx).1 e he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv x hx
    let g := fun z : E => f (x + z)
    let G := fun z : E => D (x + z)
    have hg : ∀ z : E, ‖z‖ ≤ d → HasFDerivAt g (G z) z := by
      intro z hz
      exact (hasFDerivAt_comp_add_left x).mpr (hder x hx z hz)
    have hG : ∀ z : E, ‖z‖ ≤ d → ‖G z‖ ≤ M := by
      intro z hz
      exact (hdiff (x + z) (hshift x hx z hz)).2
    simpa only [g, Q, add_zero] using
      normalized_ball_estimate g G hd hM hg hG v hv
  · intro p A _hp hA hholder v hv x hx y hy
    have hC : 0 ≤ A * dist x y ^ p :=
      mul_nonneg hA (Real.rpow_nonneg dist_nonneg _)
    have hpair : ∀ z : E, ‖z‖ ≤ d →
        ‖D (x + z) - D (y + z)‖ ≤ A * dist x y ^ p := by
      intro z hz
      have hb := hholder (x + z) (hshift x hx z hz)
        (y + z) (hshift y hy z hz)
      have heq : dist (x + z) (y + z) = dist x y := by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]
      rw [heq] at hb
      exact hb
    exact simultaneous_translation f D hd hC x y
      (hder x hx) (hder y hy) hpair v hv
  · intro p A _hp hA hholder x hx y hy
    let R := fun v : E => Q v x - Q v y
    let L := D x - D y
    have hC : 0 ≤ A * dist x y ^ p :=
      mul_nonneg hA (Real.rpow_nonneg dist_nonneg _)
    have hR : ∀ v : E, ‖v‖ ≤ d → ‖R v‖ ≤ A * dist x y ^ p := by
      intro v hv
      exact hholder v hv x hx y hy
    apply operator_bound_of_ray_limits hd hC R L hR
    intro e he
    have hxlim := hlim x (hbase x hx) e he
    have hylim := hlim y (hbase y hy) e he
    simpa only [R, L, sub_apply] using hxlim.sub hylim
  · intro p q A _hp _hq hA hmixed x hx h k hh hk
    have hx0 : x ∈ V := hbase x hx
    have hxh : x + h ∈ V := hshift x hx h hh
    have hxk : x + k ∈ V := hshift x hx k hk
    have hxkh : (x + k) + h ∈ V := by
      have hsum : ‖k + h‖ ≤ 2 * d := by
        calc
          ‖k + h‖ ≤ ‖k‖ + ‖h‖ := norm_add_le k h
          _ ≤ d + d := add_le_add hk hh
          _ = 2 * d := (two_mul d).symm
      exact ⟨x, hx, k + h, hsum, add_assoc x k h⟩
    let R := fun v : E =>
      (Q v ((x + k) + h) - Q v (x + k)) - (Q v (x + h) - Q v x)
    let L := (D ((x + k) + h) - D (x + k)) - (D (x + h) - D x)
    have hC : 0 ≤ A * ‖h‖ ^ p * ‖k‖ ^ q :=
      mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (norm_nonneg h) _))
        (Real.rpow_nonneg (norm_nonneg k) _)
    have hR : ∀ v : E, ‖v‖ ≤ d → ‖R v‖ ≤ A * ‖h‖ ^ p * ‖k‖ ^ q := by
      intro v hv
      exact hmixed v hv x hx h k hh hk
    apply operator_bound_of_ray_limits hd hC R L hR
    intro e he
    have hu := (hlim ((x + k) + h) hxkh e he).sub (hlim (x + k) hxk e he)
    have hl := (hlim (x + h) hxh e he).sub (hlim x hx0 e he)
    simpa only [R, L, sub_apply] using hu.sub hl

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedIncrementsControlTheRealDerivativeAndItsMixedIncrementsWithTheSameConstants
