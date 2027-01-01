import KnotHolonomy.ContractRevision20261020.NativeTubeAxisMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
Critical codimension-two cutoff for the SAME native tube.  We average a
moving finite block of the already verified radial cutoffs.  Their derivative
annuli are disjoint, so the squared L2 derivative is O((n+1)^(-1)).

This file constructs the actual cutoff and proves its geometric support
properties; no graph-domain equality or decay premise is introduced.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold
open scoped ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261030.NativeTubeCesaroCutoff
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis
open KnotHolonomy.ContractRevision20261020.NativeFredholm

def nativeTubeSeparatedRadius (R : ℝ) (n : ℕ) : ℝ := R * (1 / 4 : ℝ)^n

theorem nativeTubeSeparatedRadius_pos {R : ℝ} (hR : 0 < R) (n : ℕ) :
    0 < nativeTubeSeparatedRadius R n := by
  unfold nativeTubeSeparatedRadius
  positivity

theorem nativeTubeSeparatedRadius_succ (R : ℝ) (n : ℕ) :
    nativeTubeSeparatedRadius R (n+1) = nativeTubeSeparatedRadius R n / 4 := by
  simp only [nativeTubeSeparatedRadius,pow_succ]
  ring

theorem nativeTubeSeparatedRadius_antitone {R : ℝ} (hR : 0 ≤ R) :
    Antitone (nativeTubeSeparatedRadius R) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [nativeTubeSeparatedRadius_succ]
  have hn : 0 ≤ nativeTubeSeparatedRadius R n := by
    unfold nativeTubeSeparatedRadius
    positivity
  linarith

theorem nativeTubeSeparatedRadius_separated {R : ℝ} (hR : 0 < R)
    {m n : ℕ} (hmn : m < n) :
    2 * nativeTubeSeparatedRadius R n < nativeTubeSeparatedRadius R m := by
  have h := nativeTubeSeparatedRadius_antitone hR.le (Nat.succ_le_iff.mpr hmn)
  rw [nativeTubeSeparatedRadius_succ] at h
  have hm := nativeTubeSeparatedRadius_pos hR m
  linarith

theorem nativeTubeSeparatedRadius_tendsto (R : ℝ) :
    Tendsto (nativeTubeSeparatedRadius R) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (1 / 4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  change Tendsto (fun n : ℕ => R * (1 / 4 : ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using hp.const_mul R

theorem nativeTubeAxisCutoff_fderiv_zero_inside (r : ℝ) (hr : 0 < r)
    (x : R3) (hx : ‖tubeBaseNormalCoordinates x‖ < r) :
    fderiv ℝ (nativeTubeAxisCutoff r) x = 0 := by
  have hn : ∀ᶠ y in 𝓝 x, ‖tubeBaseNormalCoordinates y‖ < r :=
    tubeBaseNormalCoordinates.continuous.norm.continuousAt.eventually (gt_mem_nhds hx)
  have he : nativeTubeAxisCutoff r =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hn] with y hy
    exact nativeTubeAxisCutoff_zero r hr y hy.le
  rw [he.fderiv_eq,fderiv_const_apply]

/-- A nonzero derivative belongs to its literal closed radial annulus. -/
theorem nativeTubeAxisCutoff_fderiv_nonzero_annulus (r : ℝ) (hr : 0 < r)
    (x : R3) (hx : fderiv ℝ (nativeTubeAxisCutoff r) x ≠ 0) :
    r ≤ ‖tubeBaseNormalCoordinates x‖ ∧ ‖tubeBaseNormalCoordinates x‖ ≤ 2*r := by
  constructor
  · exact le_of_not_gt (fun h => hx (nativeTubeAxisCutoff_fderiv_zero_inside r hr x h))
  · exact le_of_not_gt (fun h => hx (nativeTubeAxisCutoff_fderiv_zero r hr x h))

/-- The actual derivative annuli, at ratio four, are pairwise disjoint. -/
theorem nativeTubeSeparatedRadius_fderiv_unique {R : ℝ} (hR : 0 < R)
    (x : R3) {m n : ℕ}
    (hm : fderiv ℝ (nativeTubeAxisCutoff (nativeTubeSeparatedRadius R m)) x ≠ 0)
    (hn : fderiv ℝ (nativeTubeAxisCutoff (nativeTubeSeparatedRadius R n)) x ≠ 0) : m = n := by
  have ham := nativeTubeAxisCutoff_fderiv_nonzero_annulus _
    (nativeTubeSeparatedRadius_pos hR m) x hm
  have han := nativeTubeAxisCutoff_fderiv_nonzero_annulus _
    (nativeTubeSeparatedRadius_pos hR n) x hn
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · have hsep := nativeTubeSeparatedRadius_separated hR hmn
    linarith
  · exact hmn
  · have hsep := nativeTubeSeparatedRadius_separated hR hnm
    linarith

def nativeTubeCesaroCutoff (R : ℝ) (n : ℕ) (x : R3) : ℝ :=
  ((n+1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n+1),
    nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x

def nativeTubeSourceCesaroCutoff (R : ℝ) (n : ℕ) (x : Source) : ℝ :=
  ((n+1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n+1),
    nativeTubeSourceAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x

theorem nativeTubeCesaroCutoff_eq_source (R : ℝ) (n : ℕ) (x : R3) :
    nativeTubeCesaroCutoff R n x =
      nativeTubeSourceCesaroCutoff R n (tubeCartesianSource x) := rfl

theorem nativeTubeCesaroCutoff_contDiff (R : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (nativeTubeCesaroCutoff R n) := by
  exact contDiff_const.mul (ContDiff.sum fun j _ => nativeTubeAxisCutoff_contDiff _)

theorem nativeTubeSourceCesaroCutoff_contMDiff (R : ℝ) (n : ℕ) :
    ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ (nativeTubeSourceCesaroCutoff R n) := by
  exact contMDiff_const.mul (ContMDiff.sum fun j _ => nativeTubeSourceAxisCutoff_contMDiff _)

theorem nativeTubeSourceCesaroCutoff_cover (R : ℝ) (n degree : ℕ) (x : Source) :
    nativeTubeSourceCesaroCutoff R n (tubeSourceCover degree x) =
      nativeTubeSourceCesaroCutoff R n x := by
  simp only [nativeTubeSourceCesaroCutoff,nativeTubeSourceAxisCutoff_cover]

theorem nativeTubeCesaroCutoff_bounds (R : ℝ) (n : ℕ) (x : R3) :
    0 ≤ nativeTubeCesaroCutoff R n x ∧ nativeTubeCesaroCutoff R n x ≤ 1 := by
  have hc : 0 < ((n+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsum0 : 0 ≤ ∑ j : Fin (n+1),
      nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x :=
    Finset.sum_nonneg (fun _ _ => (nativeTubeAxisCutoff_bounds _ x).1)
  have hsum1 : (∑ j : Fin (n+1),
      nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x) ≤ ((n+1 : ℕ) : ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin (n+1)) _ => (nativeTubeAxisCutoff_bounds
        (nativeTubeSeparatedRadius R (n+j.val)) x).2))
  refine ⟨mul_nonneg (inv_nonneg.mpr hc.le) hsum0,?_⟩
  change ((n+1 : ℕ) : ℝ)⁻¹ * _ ≤ 1
  calc
    _ ≤ ((n+1 : ℕ) : ℝ)⁻¹ * ((n+1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hc.le)
    _ = 1 := inv_mul_cancel₀ hc.ne'

theorem nativeTubeCesaroCutoff_zero {R : ℝ} (hR : 0 < R) (n : ℕ) (x : R3)
    (hx : ‖tubeBaseNormalCoordinates x‖ ≤ nativeTubeSeparatedRadius R (2*n)) :
    nativeTubeCesaroCutoff R n x = 0 := by
  have hz (j : Fin (n+1)) :
      nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x = 0 := by
    apply nativeTubeAxisCutoff_zero _ (nativeTubeSeparatedRadius_pos hR _) x
    exact hx.trans (nativeTubeSeparatedRadius_antitone hR.le (by omega))
  simp only [nativeTubeCesaroCutoff,hz,Finset.sum_const_zero,mul_zero]

theorem nativeTubeCesaroCutoff_one {R : ℝ} (hR : 0 < R) (n : ℕ) (x : R3)
    (hx : 2 * nativeTubeSeparatedRadius R n ≤ ‖tubeBaseNormalCoordinates x‖) :
    nativeTubeCesaroCutoff R n x = 1 := by
  have ho (j : Fin (n+1)) :
      nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x = 1 := by
    apply nativeTubeAxisCutoff_one _ (nativeTubeSeparatedRadius_pos hR _) x
    exact (mul_le_mul_of_nonneg_left
      (nativeTubeSeparatedRadius_antitone hR.le (Nat.le_add_right _ _)) (by norm_num)).trans hx
  simp only [nativeTubeCesaroCutoff,ho,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (by positivity)

theorem nativeTubeCesaroCutoff_eventually_one {R : ℝ} (hR : 0 < R)
    (x : R3) (hx : tubeBaseNormalCoordinates x ≠ 0) :
    ∀ᶠ n in atTop, nativeTubeCesaroCutoff R n x = 1 := by
  have ht : Tendsto (fun n => 2 * nativeTubeSeparatedRadius R n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (nativeTubeSeparatedRadius_tendsto R).const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with n hn
  exact nativeTubeCesaroCutoff_one hR n x hn.le

theorem nativeTubeCesaroCutoff_fderiv (R : ℝ) (n : ℕ) (x : R3) :
    fderiv ℝ (nativeTubeCesaroCutoff R n) x = ((n+1 : ℕ) : ℝ)⁻¹ •
      ∑ j : Fin (n+1), fderiv ℝ
        (nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val))) x := by
  unfold nativeTubeCesaroCutoff
  rw [fderiv_const_mul (DifferentiableAt.fun_sum (fun j _ =>
    (nativeTubeAxisCutoff_contDiff _).differentiable (by simp) x))]
  congr 1
  exact fderiv_fun_sum (fun j _ =>
    (nativeTubeAxisCutoff_contDiff _).differentiable (by simp) x)

theorem nativeTubeCesaroCutoff_fderiv_energy {R : ℝ} (hR : 0 < R)
    (n : ℕ) (x : R3) :
    ‖fderiv ℝ (nativeTubeCesaroCutoff R n) x‖ₑ^2 =
      (((n+1 : ℕ) : ℝ≥0∞)⁻¹)^2 *
        ∑ j : Fin (n+1), ‖fderiv ℝ
          (nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val))) x‖ₑ^2 := by
  classical
  let D (j : Fin (n+1)) :=
    fderiv ℝ (nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val))) x
  have hezero : ‖(0 : R3 →L[ℝ] ℝ)‖ₑ = 0 := by
    rw [← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  have hsum : ‖∑ j : Fin (n+1), D j‖ₑ^2 = ∑ j : Fin (n+1), ‖D j‖ₑ^2 := by
    by_cases h : ∃ j : Fin (n+1), D j ≠ 0
    · obtain ⟨j,hj⟩ := h
      have hz (k : Fin (n+1)) (hkj : k ≠ j) : D k = 0 := by
        by_contra hk
        have he := nativeTubeSeparatedRadius_fderiv_unique hR x hk hj
        exact hkj (Fin.ext (Nat.add_left_cancel he))
      rw [Finset.sum_eq_single j (fun k _ hkj => hz k hkj) (by simp),
        Finset.sum_eq_single j (fun k _ hkj => by rw [hz k hkj,hezero,zero_pow (by decide)]) (by simp)]
    · have hz : ∀ j : Fin (n+1), D j = 0 := by simpa only [not_exists,not_not] using h
      simp only [hz,Finset.sum_const_zero,hezero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [nativeTubeCesaroCutoff_fderiv,enorm_smul,mul_pow,enorm_inv (by positivity),
    Real.enorm_natCast]
  exact congrArg (fun z : ℝ≥0∞ => (((n+1 : ℕ) : ℝ≥0∞)⁻¹)^2 * z) hsum

/-- No fresh capacity assumption: the old native-tube energy bound and
the just-proved disjoint annuli give an actual decaying bound. -/
theorem nativeTubeCesaroCutoff_compact_lintegral_bound
    {R : ℝ} (hR : 0 < R) (Q : Set R3) (hQ : IsCompact Q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ x in Q, ‖fderiv ℝ (nativeTubeCesaroCutoff R n) x‖ₑ^2) ≤
        ((n+1 : ℕ) : ℝ≥0∞)⁻¹ * M := by
  obtain ⟨M,hM,hbound⟩ := nativeTubeAxisCutoff_compact_lintegral_bound Q hQ
  refine ⟨M,hM,?_⟩
  intro n
  let a : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞)
  have ha0 : a ≠ 0 := by simp [a]
  have hat : a ≠ ⊤ := by simp [a]
  have hmeas (j : Fin (n+1)) : Measurable (fun x : R3 =>
      ‖fderiv ℝ (nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val))) x‖ₑ^2) :=
    ((nativeTubeAxisCutoff_contDiff _).continuous_fderiv (by simp)).measurable.enorm.pow_const 2
  calc
    _ = a⁻¹^2 * ∑ j : Fin (n+1),
        ∫⁻ x in Q, ‖fderiv ℝ
          (nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val))) x‖ₑ^2 := by
      simp_rw [nativeTubeCesaroCutoff_fderiv_energy hR]
      rw [lintegral_const_mul' _ _ (by simp),lintegral_finsetSum _ (fun j _ => hmeas j)]
    _ ≤ a⁻¹^2 * (a * M) := by
      have hs : (∑ j : Fin (n+1),
          ∫⁻ x in Q, ‖fderiv ℝ
            (nativeTubeAxisCutoff (nativeTubeSeparatedRadius R (n+j.val))) x‖ₑ^2) ≤ a * M := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
          (Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin (n+1)) _ =>
            hbound (nativeTubeSeparatedRadius R (n+j.val)) (nativeTubeSeparatedRadius_pos hR _)))
      exact mul_le_mul (le_refl _) hs zero_le zero_le
    _ = a⁻¹ * M := by
      rw [pow_two,← mul_assoc, mul_assoc a⁻¹ a⁻¹ a, ENNReal.inv_mul_cancel ha0 hat,mul_one]

theorem nativeTubeCesaroCutoff_compact_lintegral_tendsto_zero
    {R : ℝ} (hR : 0 < R) (Q : Set R3) (hQ : IsCompact Q) :
    Tendsto (fun n => ∫⁻ x in Q, ‖fderiv ℝ (nativeTubeCesaroCutoff R n) x‖ₑ^2)
      atTop (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := nativeTubeCesaroCutoff_compact_lintegral_bound hR Q hQ
  have hi : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hm := ENNReal.Tendsto.mul_const hi (Or.inr hM.ne) (b := M)
  have hu : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0∞)⁻¹ * M) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [zero_mul] using hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds hu (fun _ => zero_le) hbound

#print axioms nativeTubeSeparatedRadius_fderiv_unique
#print axioms nativeTubeCesaroCutoff_zero
#print axioms nativeTubeCesaroCutoff_eventually_one
#print axioms nativeTubeCesaroCutoff_compact_lintegral_tendsto_zero
end KnotHolonomy.ContractRevision20261030.NativeTubeCesaroCutoff
